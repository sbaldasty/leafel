import Translator.Validity

/-! Calls in contracts and laws.

A law assumes the `requires` of a call where that is about the values the law quantifies
over. It must show the rest: whatever is about another routine's result, or about constants.
Contracts follow the same rule. They don't choose the parameters and `result`, so they must
show that those are allowed.

What is assumed goes next to the call, so that it doesn't weaken the rest of the law. Under
`∀ x` it is a premise, and under `∃ x` it is one more thing that `x` must satisfy. -/

namespace Leafel

/-- Check that `e` can be a value in Lean, and not only a proposition. -/
def Pure.checkValue (fns : List String) (e : Pure) (pos : Pos) (what : String := "an argument") :
    Except SourceError Unit := do
  unless e.decidable fns do throw ⟨pos, s!"a condition that can't be tested can't be {what}"⟩

/-- What has been declared before the clause being checked. -/
structure Declared where
  sigs : List Signature
  records : List CheckedRecord
  predicates : List CheckedPredicate

private abbrev M := ReaderT Declared (Except SourceError)

/-- A quantified variable. The innermost comes first in a list of these. -/
private structure Bound where
  name : String
  all : Bool
  /-- Is the quantifier itself asserted, as opposed to denied or assumed? -/
  positive : Bool
  /-- Does the law choose the value? If not, it comes from a routine's result or a constant. -/
  given : Bool
  /-- Are we inside an operand, such as a side of `=`? Then nothing about the variable can
  be assumed here: that has to wait until we are back outside. -/
  outside : Bool := false
  deriving Inhabited

/-- Something to assume about the variable bound at `depth`, and anything outside it. -/
private structure Assumption where
  depth : Nat
  prop : Pure

private structure Guarded (α : Type) where
  val : α
  /-- Not part of `val` yet. -/
  assumed : List Assumption := []
  duties : List Duty := []
  deriving Inhabited

private def Guarded.map {α β : Type} (f : α → β) (g : Guarded α) : Guarded β := { g with val := f g.val }

/-- Change the statements that go with `g`. -/
private def Guarded.under {α : Type} (f : Pure → Pure) (g : Guarded α) : Guarded α :=
  { g with assumed := g.assumed.map fun a => { a with prop := f a.prop }
           duties := g.duties.map fun d => { d with prop := f d.prop } }

private def Guarded.and {α β γ : Type} (f : α → β → γ) (a : Guarded α) (b : Guarded β) : Guarded γ :=
  { val := f a.val b.val, assumed := a.assumed ++ b.assumed, duties := a.duties ++ b.duties }

/-- Is this about values that the law chooses, and not about what a routine returns? Then
which is innermost? The law can choose functions too, unlike those that are parameters. -/
private def about (scope : List Bound) (p : Pure) : Option Nat := do
  let rec go : List Bound → List String → List (Nat × Bound)
    | [], _ => []
    | b :: rest, seen =>
      if seen.contains b.name || !p.mentions b.name then go rest (b.name :: seen)
      else (rest.length, b) :: go rest (b.name :: seen)
  let found := go scope []
  guard (p.routines.isEmpty && p.calledVars.all (fun f => scope.any (·.name == f)) && found.all (·.2.given))
  (found.head?).map (·.1)

/-- Put what is assumed next to `g`, except for what has to wait. -/
private def place (scope : List Bound) (positive : Bool) (g : Guarded Pure) : Guarded Pure := Id.run do
  let bound (a : Assumption) : Bound := scope[scope.length - 1 - a.depth]!
  let (wait, here) := g.assumed.partition (bound · |>.outside)
  let here := here.foldl (init := []) fun out a => if out.any (·.prop == a.prop) then out else out ++ [a]
  let here := here.mergeSort (·.depth ≤ ·.depth)
  let val := here.foldr (init := g.val) fun a p =>
    let b := bound a
    .bin (if b.all == (b.positive == positive) then .imp else .and) a.prop p
  let duties := g.duties.map fun d =>
    { d with prop := here.foldr (init := d.prop) fun a p => .bin .imp a.prop p }
  return { val, assumed := wait, duties }

mutual

/-- Go through the logical structure of a law. `known` holds wherever `e` matters. -/
private partial def guardProp (scope : List Bound) (positive : Bool) (known : List Pure) (e : Pure) :
    M (Guarded Pure) := do
  match e with
  | .not a => return (← guardProp scope (!positive) known a).map .not
  -- As in code, the right-hand side matters only if the left-hand side doesn't settle the answer.
  | .bin .and a b | .bin .imp a b =>
    let op := if e matches .bin .and .. then Op.and else .imp
    let a ← guardProp scope (if op == .and then positive else !positive) known a
    let b ← guardProp scope positive (known ++ a.val.conjuncts) b
    return a.and (.bin op) (b.under (.bin .imp a.val))
  | .bin .or a b =>
    let a ← guardProp scope positive known a
    let b ← guardProp scope positive known b
    return a.and (.bin .or) (b.under (.bin .imp (.not a.val)))
  | .quant all x over body =>
    let range : Guarded (Ty ⊕ Pure) ← match over with
      | .inl t => pure { val := .inl t }
      | .inr xs => do pure ((← guardValue scope known xs).map .inr)
    let given := match range.val with | .inl _ => true | .inr xs => (about scope xs).isSome
    let body ← guardProp ({ name := x, all, positive, given } :: scope) positive
      (known.filter (!·.mentions x)) body
    let close (p : Pure) : Pure :=
      if !p.mentions x && range.val matches .inl _ then p else .quant true x range.val p
    return place scope positive (range.and (fun r b => .quant all x r b) (body.under close))
  | .holds p args =>
    let sigs := (← read).sigs
    let partial_ := args.any fun
      | .routine f _ => sigs.any fun s => s.name == f && !s.requires.isEmpty
      | _ => false
    -- Write the predicate out, since what it has to assume depends on the routine.
    if partial_ then
      if let some p := (← read).predicates.find? (·.name == p) then
        let τ := (p.params.zip args).foldl (init := []) fun τ ((_, t), a) => (t.unify τ a.ty).getD τ
        let s ← read
        return ← guardProp scope positive known
          (((p.body.instTypes τ).subst ((p.params.map (·.1)).zip args)).expand s.records s.predicates)
    return place scope positive ((← guardValues scope known args).map (.holds p))
  | e => return place scope positive (← guardValue scope known e)

/-- Go through an operand, which is neither asserted nor denied. -/
private partial def guardValue (scope : List Bound) (known : List Pure) (e : Pure) : M (Guarded Pure) := do
  match e with
  | .var .. | .routine .. | .leanFn .. | .int _ | .bool _ | .string _ | .default _ => return { val := e }
  -- A domain is a routine's `requires`, whose calls are allowed wherever it holds.
  | .valid _ | .lam .. => return { val := e }
  | .bridged p args t => return (← guardValues scope known args).map (.bridged p · t)
  -- That a function is defined somewhere is what allows calls to it.
  | .allows f args => return (← guardValues scope known args).map (.allows f)
  | .make r c ts es => return (← guardValues scope known es).map (.make r c ts)
  | .field a r f t => return (← guardValue scope known a).map (.field · r f t)
  | .list t es => return (← guardValues scope known es).map (.list t)
  | .neg a => return (← guardValue scope known a).map .neg
  | .length a => return (← guardValue scope known a).map .length
  | .value a => return (← guardValue scope known a).map .value
  | .ite c a b =>
    let c ← guardValue scope known c
    let a ← guardValue scope (known ++ c.val.conjuncts) a
    let b ← guardValue scope known b
    let branches := (a.under (.bin .imp c.val)).and Prod.mk (b.under (.bin .imp (.not c.val)))
    return c.and (fun c (a, b) => .ite c a b) branches
  -- In a case, as in a branch of `if`, it is known which form the value has. The law doesn't
  -- choose the parts, so it can't assume anything about them: it must show it.
  | .cases xs arms n =>
    let gx ← guardValue scope known xs
    let mut out : Guarded (List (Case Pure)) := { val := [] }
    for a in arms do
      let parts := a.vars.map fun (y, t) => Pure.var y t
      let inner := a.vars.reverse.map (fun (y, _) => ({ name := y, all := true, positive := true, given := false } : Bound))
      let form := Pure.bin .eq gx.val (xs.ty.ctorValue a.ctor parts)
      let body ← guardValue (inner ++ scope) ((known.filter fun k => !a.vars.any (k.mentions ·.1)) ++ [form]) a.body
      let close (p : Pure) : Pure := a.vars.foldr (init := .bin .imp form p) fun (y, t) p => .quant true y (.inl t) p
      out := out.and (fun cs b => cs ++ [{ a with body := b }]) (body.under close)
    return gx.and (.cases · · n) out
  | .not _ | .bin .and .. | .bin .or .. | .bin .imp .. | .quant .. | .holds .. | .forallTypes .. =>
    guardProp (scope.map ({ · with outside := true })) true known e
  | .bin op a b => return (← guardValue scope known a).and (.bin op) (← guardValue scope known b)
  | .app f t args pos =>
    let args ← guardValues scope known args
    for a in args.val do a.checkValue (fnRecords (← read).records) pos
    let mut out := args.map fun args => Pure.app f t args pos
    -- A call to a function that isn't a routine must be where the function is defined.
    unless f matches .routine .. do
      let p := Pure.allows f args.val
      if known.contains p then return out
      match about scope p with
      | some depth => out := { out with assumed := out.assumed ++ [{ depth, prop := p }] }
      | none =>
        out := { out with duties := out.duties ++ [{ pos, routine := f.fnName, clause := "allows", text := "", prop := p }] }
      return out
    let .routine f _ := f | return out
    let some sig := (← read).sigs.find? (·.name == f) | return out
    let s ← read
    let sig := sig.instExpand s.records s.predicates
      ((sig.params.zip args.val).foldl (init := []) fun τ ((_, t), a) => (t.unify τ a.ty).getD τ)
    for (c, p) in sig.requires.flatMap (fun c => c.prop.conjuncts.map (c, ·)) do
      -- A function from Lean given for a parameter brings the validity of its results.
      let p := (p.subst ((sig.params.map (·.1)).zip args.val)).expand s.records s.predicates
      if known.contains p then continue
      match about scope p with
      | some depth => out := { out with assumed := out.assumed ++ [{ depth, prop := p }] }
      | none =>
        let duty : Duty := { pos, routine := f, clause := c.name, text := c.text, prop := p }
        out := { out with duties := out.duties ++ [duty] }
    return out

private partial def guardValues (scope : List Bound) (known : List Pure) (es : List Pure) :
    M (Guarded (List Pure)) := do
  let mut out : Guarded (List Pure) := { val := [] }
  for e in es do out := out.and (fun es e => es ++ [e]) (← guardValue scope known e)
  return out

end

/-- What `p` comes to, given that `known` holds: `p` with what it assumes about the calls in
it placed next to them, and what it must show for them to be allowed. -/
def guardCalls (declared : Declared) (known : List Pure) (p : Pure) : Except SourceError (Pure × List Duty) := do
  let g ← (guardProp [] true known p).run declared
  return (g.val, g.duties)

end Leafel
