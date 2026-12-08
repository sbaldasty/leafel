import Leafel.Prove

/-! # The `routine` command

    routine f (x : A) : B
      requires P x
      ensures Q x result
      := body

expands to ordinary Lean declarations:

    def f.impl (x : A) (pre : P x := by leafel_requires) : { result : B // Q x result } := body
    def f      (x : A) (pre : P x := by leafel_requires) : B := (f.impl x).val
    theorem f.post (x : A) (pre : P x) : Q x (f x)

Callers use `f`, which returns a plain `B`. `f` is irreducible and `f.post` is
registered with `grind`, so the contract is all the automation knows about it.

A recursive routine also has a variant, `decreases m x`. Its body becomes a
separate, non-recursive definition that is handed its recursive calls:

    def f.body (x : A) (pre : P x)
        (f : ∀ y, (P y := by leafel_requires) → (m y < m x := by leafel_decreases) →
          { result : B // Q y result }) : { result : B // Q x result } := body

So inside the body, termination is one more precondition of calling `f`. It also
keeps `f` opaque to the automation. If `grind` could see the real recursive
function, its proofs would mention it, and Lean would demand termination proofs
for those mentions too. -/

namespace Leafel
open Lean Elab Command Parser

syntax requiresClause := ppLine "requires " term
syntax ensuresClause := ppLine "ensures " term
syntax decreasesClause := ppLine "decreases " term

syntax (name := routineCmd) (docComment)? "routine " ident (ppSpace bracketedBinder)* " : " term
  (requiresClause)* (ensuresClause)* (decreasesClause)? ppLine ":= " term : command

/-- Name branch conditions and match equations, so that obligations arising
inside a branch can use them. (Lean's plain `if c then a else b` doesn't put `c`
in scope in `a`.) -/
private partial def nameConditions (body : Term) : CommandElabM Term := do
  let out ← body.raw.replaceM fun
    | `(if $c:term then $a else $b) => do
      let c ← nameConditions c
      let a ← nameConditions a
      let b ← nameConditions b
      return some (← `(if h : $c then $a else $b))
    | `(Term.matchDiscr| $e:term) => do
      let e ← nameConditions e
      return some (← `(Term.matchDiscr| h : $e))
    | _ => return none
  return ⟨out⟩

/-- Turn recursive calls `f a b` into `(self a b).val`. The type of `self a b`
carries the postcondition, so the body may rely on its own contract. -/
private partial def redirectCalls (f self : Ident) (arity : Nat) (body : Term) :
    StateT Bool CommandElabM Term := do
  let out ← body.raw.replaceM fun stx => do
    match stx with
    | `($g:ident $args*) =>
      if g.getId != f.getId then return none
      if args.size != arity then
        throwErrorAt stx "recursive call to `{f.getId}` must pass exactly {arity} argument(s)"
      set true
      let args ← args.mapM fun a => redirectCalls f self arity ⟨a.raw⟩
      return some (← withRef stx `(Subtype.val ($self $args*)))
    | _ =>
      if stx.isIdent && stx.getId == f.getId then
        throwErrorAt stx "`{f.getId}` can only be called directly inside its own body"
      return none
  return ⟨out⟩

/-- Push the postcondition down to each result expression, so every path is
proved separately and a failure is reported on the path that caused it. -/
private partial def proveLeaves (prove : Term → CommandElabM Term) (body : Term) :
    CommandElabM Term := withRef body do
  match body with
  | `(($e:term)) => proveLeaves prove e
  | `(if $h : $c then $a else $b) => do
    let a ← proveLeaves prove a
    let b ← proveLeaves prove b
    `(if $h : $c then $a else $b)
  | `(let $d:letDecl; $e) => do
    let e ← proveLeaves prove e
    `(let $d:letDecl; $e)
  | `(have $d:letDecl; $e) => do
    let e ← proveLeaves prove e
    `(have $d:letDecl; $e)
  | `(match $ds:matchDiscr,* with $alts:matchAlt*) => do
    -- A `matchAlt` is `"|" patterns "=>" rhs`.
    let alts ← alts.mapM fun alt => do
      let rhs ← proveLeaves prove ⟨alt.raw[3]⟩
      return (⟨alt.raw.setArg 3 rhs⟩ : TSyntax ``Term.matchAlt)
    `(match $ds:matchDiscr,* with $alts:matchAlt*)
  | _ => prove body

/-- The names a routine's binders introduce, and whether each is explicit. -/
private def params (binders : Array (TSyntax ``Term.bracketedBinder)) :
    CommandElabM (Array (Ident × Bool)) := do
  let mut xs := #[]
  for b in binders do
    let (ids, explicit) ← match b with
      | `(bracketedBinder| ($ids* : $_)) => pure (ids.map (·.raw), true)
      | `(bracketedBinder| {$ids* $[: $_]?}) => pure (ids.map (·.raw), false)
      | `(bracketedBinder| [$id:ident : $_]) => pure (#[id.raw], false)
      | `(bracketedBinder| [$_:term]) => pure (#[(← `(inst)).raw], false)
      | _ => throwErrorAt b "unsupported parameter: use `(x : T)`, `\{x : T}` or `[C T]`"
    for x in ids do
      unless x.isIdent do throwErrorAt x "routine parameters must be named"
      xs := xs.push (⟨x⟩, explicit)
  return xs

/-- Elaborate an application and beta-reduce it. -/
elab "leafel_beta% " t:term : term => do
  return (← instantiateMVars (← Term.elabTermAndSynthesize t none)).headBeta

elab_rules : command
  | `(command| $[$doc:docComment]? routine $f $binders* : $ty
        $pres:requiresClause* $posts:ensuresClause* $[$variant:decreasesClause]? := $body) => do
    let impl := mkIdentFrom f (f.getId ++ `impl)
    let bodyFn := mkIdentFrom f (f.getId ++ `body)
    let post := mkIdentFrom f (f.getId ++ `post)
    let self := mkIdent (.mkSimple f.getId.getString!)
    let result := mkIdent `result
    let label := Syntax.mkStrLit f.getId.toString
    let allXs ← params binders
    let xs := allXs.filterMap fun (x, explicit) => if explicit then some x else none
    -- Each clause is `keyword term`.
    let pres : Array Term := pres.map fun c => ⟨c.raw[1]⟩
    let posts : Array Term := posts.map fun c => ⟨c.raw[1]⟩
    let hasPosts := !posts.isEmpty
    let posts ← if posts.isEmpty then pure #[← `(True)] else pure posts

    -- Unhygienic on purpose: Lean's errors show these names, and manual proofs can use them.
    let hs := pres.mapIdx fun i _ => mkIdent (.mkSimple s!"pre{i + 1}")
    let smaller := mkIdent `smaller
    let checkedPres ← (hs.zip pres).mapM fun (h, p) =>
      `(bracketedBinder| ($h : $p := by leafel_requires $label))
    let givenPres ← (hs.zip pres).mapM fun (h, p) => `(bracketedBinder| ($h : $p))
    let args : Array Term := (xs ++ hs).map fun x => ⟨x.raw⟩
    let ensured ← posts.pop.foldrM (fun p acc => `($p ∧ $acc)) posts.back!

    let body ← nameConditions body
    let (body, recursive) ← (redirectCalls f self xs.size body).run false
    let body ← proveLeaves (body := body) fun leaf => do
      let prove ← `(by leafel_ensures $label)
      let proof ← posts.pop.foldrM (fun _ acc => `(And.intro $prove $acc)) prove
      `(Subtype.mk ($leaf : $ty) $proof)
    let implTy ← `({ $result:ident : $ty // $ensured })

    match recursive, variant with
    | false, none =>
      elabCommand (← `(def $impl $binders* $checkedPres* : $implTy := $body))
    | false, some v => throwErrorAt v "`{f.getId}` is not recursive, so it needs no `decreases`"
    | true, none => throwErrorAt f "`{f.getId}` is recursive, so it needs a `decreases` clause"
    | true, some v =>
      let m : Term := ⟨v.raw[1]⟩
      -- `bound` is the caller's variant; the inner binders shadow its parameters.
      elabCommand (← `(@[inline] def $bodyFn $binders* $givenPres*
        ($self : leafel_beta% ((fun (bound : Nat) => ∀ $binders* $checkedPres*
          ($smaller : $m < bound := by leafel_decreases $label), $implTy) $m)) : $implTy := $body))
      let names := allXs.map (·.1) ++ hs
      elabCommand (← `(def $impl $binders* $checkedPres* : $implTy :=
          $bodyFn $args* (@fun $names* $smaller => $impl $args*)
        termination_by $m
        decreasing_by exact $smaller))

    elabCommand (← `($[$doc:docComment]? @[irreducible] def $f $binders* $checkedPres* : $ty :=
      Subtype.val ($impl $args*)))
    if hasPosts then
      elabCommand (← `(theorem $post $binders* $givenPres* :
        leafel_beta% ((fun ($result : $ty) => $ensured) ($f $args*)) := by
          unfold $f; exact Subtype.property ($impl $args*)))
      elabCommand (← `(grind_pattern $post => $f $args*))

end Leafel
