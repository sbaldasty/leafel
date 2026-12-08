import Translator.Syntax

/-! Type checking, and lowering to a small core language in which every step that
could fail (a call or a division) stands on its own. -/

namespace Leafel

/-- Type-checked expressions that can't fail. Contracts are made of these. -/
inductive Pure where
  | var (x : String) (ty : Ty)
  | int (value : Nat)
  | bool (value : Bool)
  | string (value : String)
  | list (elem : Ty) (elems : List Pure)
  | bin (op : Op) (a b : Pure)
  | not (a : Pure)
  | neg (a : Pure)
  | ite (c a b : Pure)
  | length (a : Pure)
  /-- A `Bool` value put in place of a variable. It is printed the way Lean sees it. -/
  | value (a : Pure)
  | quant (all : Bool) (x : String) (over : Ty ⊕ Pure) (body : Pure)
  | cases (xs ifNil : Pure) (head tail : String) (ifCons : Pure)
  /-- The value of a function. In a law, every routine is a function. -/
  | app (f : String) (result : Ty) (args : List Pure)
  /-- A predicate. An argument that is a function is a `var`. -/
  | holds (predicate : String) (args : List Pure)
  deriving Inhabited

partial def Pure.ty : Pure → Ty
  | var _ t => t
  | int _ | neg _ | length _ => .int
  | bool _ | not _ | quant .. | value _ | holds .. => .bool
  | app _ t _ => t
  | cases _ a _ _ _ => a.ty
  | string _ => .string
  | list t _ => .list t
  | ite _ a _ => a.ty
  | bin op a b => match op with
    | .add | .sub | .mul | .div | .mod => .int
    | .append => a.ty
    | .cons => b.ty
    | _ => .bool

partial def Pure.mentions (x : String) : Pure → Bool
  | var y _ => x == y
  | int _ | bool _ | string _ => false
  | list _ es => es.any (mentions x)
  | bin _ a b => a.mentions x || b.mentions x
  | not a | neg a | length a | value a => a.mentions x
  | ite c a b => c.mentions x || a.mentions x || b.mentions x
  | quant _ y over body =>
    (match over with | .inl _ => false | .inr xs => xs.mentions x) || (x != y && body.mentions x)
  | cases xs a h t b => xs.mentions x || a.mentions x || (x != h && x != t && b.mentions x)
  | app f _ args => x == f || args.any (mentions x)
  | holds _ args => args.any (mentions x)

/-- Can this be tested at run time? -/
partial def Pure.testable : Pure → Bool
  | .var .. | .int _ | .bool _ | .string _ => true
  | .list _ es | .app _ _ es => es.all testable
  | .bin _ a b => a.testable && b.testable
  | .not a | .neg a | .length a | .value a => a.testable
  | .ite c a b => c.testable && a.testable && b.testable
  | .cases xs a _ _ b => xs.testable && a.testable && b.testable
  | .quant _ _ (.inl _) _ | .holds .. => false
  | .quant _ _ (.inr xs) body => xs.testable && body.testable

/-- The functions that are mentioned, whether or not they are applied. -/
partial def Pure.functions : Pure → List String
  | var f (.fn ..) => [f]
  | var .. | int _ | bool _ | string _ => []
  | list _ es | holds _ es => es.flatMap functions
  | app f _ args => f :: args.flatMap functions
  | bin _ a b => a.functions ++ b.functions
  | not a | neg a | length a | value a => a.functions
  | ite c a b => c.functions ++ a.functions ++ b.functions
  | cases xs a _ _ b => xs.functions ++ a.functions ++ b.functions
  | quant _ _ over body => (match over with | .inl _ => [] | .inr xs => xs.functions) ++ body.functions

/-- Replace variables, renaming bound variables that would capture. -/
partial def Pure.subst (σ : List (String × Pure)) : Pure → Pure
  | var x t => match σ.lookup x with
    | some (var y t) => var y t
    | some e => if e.ty == .bool then value e else e
    | none => var x t
  | value a => value (a.subst σ)
  | list t es => list t (es.map (subst σ))
  | bin op a b => bin op (a.subst σ) (b.subst σ)
  | not a => not (a.subst σ)
  | neg a => neg (a.subst σ)
  | length a => length (a.subst σ)
  | ite c a b => ite (c.subst σ) (a.subst σ) (b.subst σ)
  | app f t args => app f t (args.map (subst σ))
  | holds p args => holds p (args.map (subst σ))
  | cases xs a h t b =>
    let elemTy := match xs.ty with | .list t => t | t => t
    let h' := fresh [h, t] [] b h
    let t' := fresh [h, t] [h'] b t
    cases (xs.subst σ) (a.subst σ) h' t' (b.subst ((t, var t' xs.ty) :: (h, var h' elemTy) :: σ))
  | quant all x over body =>
    let elemTy := match over with
      | .inl t => t
      | .inr xs => match xs.ty with | .list t => t | t => t
    let y := fresh [x] [] body x
    let over := match over with | .inl t => .inl t | .inr xs => .inr (xs.subst σ)
    quant all y over (body.subst ((x, var y elemTy) :: σ))
  | e => e
where
  /-- A name based on `y` for a variable bound in `body`, where the variables in `bound`
  are being renamed and the names in `taken` can't be used. -/
  fresh (bound taken : List String) (body : Pure) (y : String) : String :=
    if taken.contains y || σ.any (·.2.mentions y) || (!bound.contains y && body.mentions y)
    then fresh bound taken body (y ++ "'") else y

/-- A checked contract clause. -/
structure Spec where
  pos : Pos
  name : String
  text : String
  prop : Pure
  deriving Inhabited

structure Signature where
  name : String
  params : List (String × Ty)
  result : Ty
  requires : List Spec
  ensures : List Spec
  decreases : Option Pure
  deriving Inhabited

/-- The type of a routine as a function. -/
def Signature.ty (sig : Signature) : Ty := sig.params.foldr (fun p t => .fn p.2 t) sig.result

structure CheckedPredicate where
  name : String
  params : List (String × Ty)
  body : Pure
  deriving Inhabited

inductive Callee where
  | routine (sig : Signature)
  | div | mod
  deriving Inhabited

inductive Core where
  | ret (pos : Pos) (value : Pure)
  /-- `let x ← f args`. -/
  | call (pos : Pos) (x : String) (f : Callee) (args : List Pure) (k : Core)
  | letIn (x : String) (value : Pure) (k : Core)
  | assert (p : Spec) (k : Core)
  | ite (c : Pure) (a b : Core)
  | cases (xs : Pure) (ifNil : Core) (head tail : String) (ifCons : Core)
  /-- `let x ← m`, where `m` branches. -/
  | join (x : String) (ty : Ty) (m k : Core)
  deriving Inhabited

structure CheckedRoutine where
  sig : Signature
  pos : Pos
  decreasesPos : Pos
  recursive : Bool
  /-- Closed statements about this routine and earlier ones, as functions. -/
  laws : List Spec
  body : Core
  deriving Inhabited

structure CheckedFile where
  predicates : List CheckedPredicate := []
  routines : List CheckedRoutine := []

/-! ## The checker -/

private structure State where
  sigs : List Signature
  predicates : List CheckedPredicate := []
  used : List String := []
  /-- Names of the `ensures`, `satisfies` and `assert` clauses so far. Each names a theorem. -/
  clauses : List String := []

private abbrev M := StateT State (Except SourceError)

/-- Variables in scope, by source name. -/
private abbrev Env := List (String × Pure)

private def err {α : Type} (pos : Pos) (message : String) : M α := throw ⟨pos, message⟩

/-- Words that can't be names: Lean's keywords, and names the generated code
relies on. If a Lean keyword is missing here, the generated files won't compile. -/
private def reserved : List String := "abbrev at attribute axiom bif break by calc catch class coinductive continue def deriving do \
   elab end example export extends finally for from fun generalizing have hiding idbg import \
   include inductive infix infixl infixr initialize instance local macro matches meta module mut \
   mutual namespace nofun nomatch noncomputable nonrec notation omit opaque open partial \
   partial_fixpoint postfix prefix private protected public recall renaming repeat reprove return \
   scoped seal section set_option show simproc sorry structure suffices syntax termination_by \
   decreasing_by theorem try universe unless unsafe unseal until using variable where while check \
   decide div length mod pure result".splitOn " "

private def checkName (pos : Pos) (x : String) : M Unit := do
  if reserved.contains x then err pos s!"`{x}` is reserved: choose another name"
  if x.front.isUpper then err pos s!"`{x}` must start with a lowercase letter"
  if x.front == '_' then err pos s!"`{x}` must start with a letter"

/-- Names that Lean or the generated files give to facts about a routine. -/
private def isTakenByLean (x : String) : Bool :=
  ["proof", "sound", "lawful", "eq_def", "eq_unfold", "congr_simp", "induct", "induct_unfolding", "mutual_induct",
   "fixpoint_induct", "partial_correctness", "fun_cases", "fun_cases_unfolding"].contains x ||
  ["eq_", "hcongr_", "match_"].any fun p =>
    x.startsWith p && x.length > p.length && (x.drop p.length).all Char.isDigit

private def checkClauseName (c : Clause) (others : List String) : M Unit := do
  checkName c.pos c.name
  if isTakenByLean c.name then err c.pos s!"`{c.name}` is reserved: choose another name"
  if others.contains c.name then err c.pos s!"there is already a clause named `{c.name}`"

/-- A name based on `x` that nothing else in the routine uses. -/
private def fresh (x : String) : M String := do
  let x := if x == "_" then "_unused" else x
  let used := (← get).used
  let rec go (fuel i : Nat) : String :=
    let y := s!"{x}_{i}"
    match fuel with
    | 0 => y
    | fuel + 1 => if used.contains y then go fuel (i + 1) else y
  let y := if used.contains x then go used.length 2 else x
  modify fun s => { s with used := y :: s.used }
  return y

def Ty.show : Ty → String
  | .int => "Int" | .bool => "Bool" | .string => "String"
  | .list (.list t) => s!"List ({(Ty.list t).show})"
  | .list t => s!"List {t.show}"
  | .fn a b => s!"{a.show} → {b.show}"

private def expectTy (pos : Pos) (wanted : Ty) (e : Pure) : M Unit := do
  unless e.ty == wanted do err pos s!"expected type {wanted.show}, but this has type {e.ty.show}"

private def mkBin (pos posA posB : Pos) (op : Op) (a b : Pure) : M Pure := do
  match op with
  | .add | .sub | .mul | .div | .mod | .lt | .le | .gt | .ge =>
    expectTy posA .int a; expectTy posB .int b
  | .and | .or | .imp => expectTy posA .bool a; expectTy posB .bool b
  | .eq | .ne => expectTy posB a.ty b
  | .append =>
    if a.ty == .int || a.ty == .bool then err pos s!"`++` joins strings or lists, not {a.ty.show}"
    expectTy posB a.ty b
  | .cons => expectTy posB (.list a.ty) b
  | .mem => expectTy posB (.list a.ty) b
  return .bin op a b

private def isNonzeroLiteral : Expr → Bool
  | .int _ n => n != 0
  | .neg _ (.int _ n) => n != 0
  | _ => false

/-- Can this be evaluated without calls, possible division by zero, or steps? -/
private partial def isPure : Expr → Bool
  | .ident .. | .int .. | .bool .. | .string .. => true
  | .list _ es => es.all isPure
  | .bin _ op a b => isPure a && isPure b && ((op != .div && op != .mod) || isNonzeroLiteral b)
  | .not _ a | .neg _ a => isPure a
  | .call _ f args => f == "length" && args.all isPure
  | .ite _ c a b => isPure c && isPure a && isPure b
  | .letIn .. | .assert .. | .cases .. => false
  | .quant .. => true

private def isEmptyList : Expr → Bool
  | .list _ [] => true
  | _ => false

/-- What type an operand must have, given the other operand. Only `[]` needs this. -/
private def hintFrom (op : Op) (other : Ty) (otherIsLeft : Bool) : Option Ty :=
  match op, otherIsLeft with
  | .cons, true | .mem, true => some (.list other)
  | .cons, false | .mem, false => match other with | .list t => some t | _ => none
  | _, _ => some other

/-- Where an expression is. Only `code` runs; a contract may be tested at run time. -/
private inductive Place where
  | code | contract | law | predicate
  deriving BEq

mutual

/-- Check an expression that can't fail. Outside of code, division is the total
mathematical function and quantifiers may range over a whole type. -/
private partial def checkPure (place : Place) (env : Env) (want : Option Ty) : Expr → M Pure
  | .ident pos x => do
    if let some e := env.lookup x then
      if e.ty matches .fn .. then err pos s!"`{x}` is a function and needs arguments"
      return e
    if (← get).predicates.any (·.name == x) then err pos s!"`{x}` is a predicate and needs arguments"
    if (← get).sigs.any (·.name == x) then err pos s!"`{x}` is a routine and needs arguments"
    if x == "result" then err pos "`result` can only be used in `ensures`"
    if place == .law then err pos s!"unknown name `{x}` (a law can't use the parameters, but it can begin with `∀ {x} : ...`)"
    err pos s!"unknown name `{x}`"
  | .int _ n => return .int n
  | .bool _ b => return .bool b
  | .string _ s => return .string s
  | .list pos es => do
    let mut elem := match want with | some (.list t) => some t | _ => none
    let mut out := []
    for e in es do
      let p ← checkPure place env elem e
      if let some t := elem then expectTy e.pos t p
      elem := some p.ty
      out := out ++ [p]
    match elem with
    | some t => return .list t out
    | none => err pos "can't tell what type of list `[]` is here"
  | .bin pos op a b => do
    let want := match op with | .append | .cons => want | _ => none
    if isEmptyList a then
      let pb ← checkPure place env want b
      let pa ← checkPure place env (hintFrom op pb.ty false) a
      mkBin pos a.pos b.pos op pa pb
    else
      let wantA := match op, want with
        | .cons, some (.list t) => some t
        | .cons, _ => none
        | _, w => w
      let pa ← checkPure place env wantA a
      let pb ← checkPure place env (hintFrom op pa.ty true) b
      mkBin pos a.pos b.pos op pa pb
  | .not _ a => do
    let p ← checkPure place env none a
    expectTy a.pos .bool p
    return .not p
  | .neg _ a => do
    let p ← checkPure place env none a
    expectTy a.pos .int p
    return .neg p
  | .call pos f args => do
    unless f == "length" do return ← checkApp place env pos f args
    let [a] := args | err pos "`length` takes one argument"
    let p ← checkPure place env none a
    let .list _ := p.ty | err a.pos s!"`length` needs a list, but this has type {p.ty.show}"
    return .length p
  | .ite _ c a b => do
    let pc ← checkPure place env none c
    expectTy c.pos .bool pc
    let pa ← checkPure place env want a
    let pb ← checkPure place env (some pa.ty) b
    expectTy b.pos pa.ty pb
    return .ite pc pa pb
  | .quant pos all x over body => do
    checkName pos x
    let (over, t) ← match over with
      | .inl t =>
        if place == .code then err pos "a quantifier over a whole type can only be used in a contract"
        pure (Sum.inl t, t)
      | .inr xs => do
        let p ← checkPure place env none xs
        let .list t := p.ty | err xs.pos s!"expected a list, but this has type {p.ty.show}"
        pure (Sum.inr p, t)
    let used := (← get).used
    let y ← fresh x
    let p ← checkPure place ((x, .var y t) :: env) none body
    -- `y` is out of scope from here on, so something else may use the name.
    modify fun s => { s with used }
    expectTy body.pos .bool p
    return .quant all y over p
  | .letIn pos .. | .assert pos .. | .cases pos .. =>
    err pos "`let`, `assert` and `match` can't be used in a contract"

/-- Check the use of a function or a predicate. -/
private partial def checkApp (place : Place) (env : Env) (pos : Pos) (f : String) (args : List Expr) : M Pure := do
  if let some (.var g (.fn a b)) := env.lookup f then
    let (params, result) := uncurry (.fn a b)
    return .app g result (← checkArgs params)
  if let some p := (← get).predicates.find? (·.name == f) then
    unless place == .law || place == .predicate do
      err pos s!"`{f}` is a predicate, so it can only be used in `satisfies` and in other predicates"
    return .holds f (← checkArgs (p.params.map (·.2)))
  match place with
  | .code | .contract => err pos s!"contracts can't call routines such as `{f}`"
  | .predicate =>
    if (← get).sigs.any (·.name == f) then
      err pos s!"predicates can't call routines such as `{f}`, but they can have functions as parameters"
    err pos s!"unknown function or predicate `{f}`"
  | .law =>
    let some sig := (← get).sigs.find? (·.name == f)
      | err pos s!"unknown routine or predicate `{f}` (both must be defined before they are used)"
    return .app f sig.result (← checkArgs (sig.params.map (·.2)))
where
  uncurry : Ty → List Ty × Ty
    | .fn a b => let (params, result) := uncurry b; (a :: params, result)
    | t => ([], t)
  checkArgs (params : List Ty) : M (List Pure) := do
    unless args.length == params.length do
      err pos s!"`{f}` takes {params.length} argument(s), but is given {args.length}"
    (args.zip params).mapM fun (a, t) => do
      let p ← if t matches .fn .. then function t a else checkPure place env (some t) a
      expectTy a.pos t p
      -- Lean needs a value here, and not a proposition.
      unless p.testable do err a.pos "a condition that can't be tested can't be an argument"
      return p
  /-- An argument that has to be a function. -/
  function (t : Ty) (a : Expr) : M Pure := do
    if let .ident _ g := a then
      if let some e := env.lookup g then return e
      if place == .law then
        if let some sig := (← get).sigs.find? (·.name == g) then return .var g sig.ty
    err a.pos s!"expected the name of a function of type {t.show}"

end

private def checkSpec (env : Env) (c : Clause) (place : Place := .contract) : M Spec := do
  let p ← checkPure place env none c.expr
  expectTy c.expr.pos .bool p
  return { pos := c.pos, name := c.name, text := c.text, prop := p }

/-- Check a clause that names a theorem about the routine. -/
private def checkGoal (env : Env) (c : Clause) (place : Place := .contract) : M Spec := do
  checkClauseName c (← get).clauses
  modify fun s => { s with clauses := c.name :: s.clauses }
  checkSpec env c place

mutual

/-- Lower `e`, then carry on with its value. `name` is what to call the value. -/
private partial def lower (env : Env) (want : Option Ty) (name : String) (e : Expr)
    (k : Pure → M Core) : M Core := do
  if isPure e then return ← k (← checkPure .code env want e)
  match e with
  | .list pos es => do
    let elem := match want with | some (.list t) => some t | _ => none
    lowerAll env (es.map fun e => (e, elem)) fun ps => do
      let t := (ps.head?.map (·.ty)).getD .int
      for (e, p) in es.zip ps do expectTy e.pos t p
      if es.isEmpty then err pos "can't tell what type of list `[]` is here"
      k (.list t ps)
  -- The right-hand side runs only if the left-hand side doesn't settle the answer.
  | .bin pos .and a b => if isPure b then strict pos .and a b else lower env want name (.ite pos a b (.bool pos false)) k
  | .bin pos .or a b => if isPure b then strict pos .or a b else lower env want name (.ite pos a (.bool pos true) b) k
  | .bin pos .imp a b => if isPure b then strict pos .imp a b else lower env want name (.ite pos a b (.bool pos true)) k
  | .bin pos op a b => strict pos op a b
  | .not _ a => lower env none "r" a fun p => do expectTy a.pos .bool p; k (.not p)
  | .neg _ a => lower env none "r" a fun p => do expectTy a.pos .int p; k (.neg p)
  | .call pos f args => do
    if f == "length" then
      let [a] := args | err pos "`length` takes one argument"
      return ← lower env none "r" a fun p => do
        let .list _ := p.ty | err a.pos s!"`length` needs a list, but this has type {p.ty.show}"
        k (.length p)
    if (← get).predicates.any (·.name == f) then
      err pos s!"`{f}` is a predicate, so it can only be used in `satisfies` and in other predicates"
    let some sig := (← get).sigs.find? (·.name == f)
      | err pos s!"unknown routine `{f}` (routines must be defined before they are used)"
    unless args.length == sig.params.length do
      err pos s!"`{f}` takes {sig.params.length} argument(s), but is given {args.length}"
    lowerAll env (args.zip (sig.params.map fun p => some p.2)) fun ps => do
      for (a, p, t) in args.zip (ps.zip (sig.params.map (·.2))) do expectTy a.pos t p
      let x ← fresh name
      return .call pos x (.routine sig) ps (← k (.var x sig.result))
  | .letIn pos x v body => do
    unless x == "_" do checkName pos x
    lower env none x v fun p => bindLet x p fun env' => lower (env' ++ env) want name body k
  | .assert pos x text p body => do
    let spec ← checkGoal env { pos, name := x, text, expr := p }
    return .assert spec (← lower env want name body k)
  -- A branch in the middle of an expression.
  | e => do
    let m ← lowerTail env want e
    let t := m.resultTy
    let x ← fresh name
    match ← k (.var x t) with
    | .ret pos (.var y t') => return if x == y then m else .join x t m (.ret pos (.var y t'))
    | k => return .join x t m k
where
  strict (pos : Pos) (op : Op) (a b : Expr) : M Core := do
    let want := match op with | .append => want | _ => none
    lower env want "r" a fun pa => lower env (hintFrom op pa.ty true) "r" b fun pb => do
      let canFail := (op == .div || op == .mod) && !isNonzeroLiteral b
      let p ← mkBin pos a.pos b.pos op pa pb
      unless canFail do return ← k p
      let x ← fresh name
      return .call pos x (if op == .div then .div else .mod) [pa, pb] (← k (.var x .int))

private partial def bindLet (x : String) (p : Pure) (k : Env → M Core) : M Core := do
  if let .var .. := p then return ← k [(x, p)]
  let y ← fresh x
  return .letIn y p (← k [(x, .var y p.ty)])

private partial def lowerAll (env : Env) (es : List (Expr × Option Ty)) (k : List Pure → M Core) :
    M Core :=
  match es with
  | [] => k []
  | (e, want) :: es => lower env want "r" e fun p => lowerAll env es fun ps => k (p :: ps)

/-- Lower an expression whose value is the final result, keeping its branches. -/
private partial def lowerTail (env : Env) (want : Option Ty) : Expr → M Core
  | .ite _ c a b =>
    lower env none "c" c fun pc => do
      expectTy c.pos .bool pc
      let ca ← lowerTail env want a
      let cb ← lowerTail env (some ca.resultTy) b
      unless ca.resultTy == cb.resultTy do
        err b.pos s!"expected type {ca.resultTy.show}, but this has type {cb.resultTy.show}"
      return .ite pc ca cb
  | .letIn pos x v body => do
    unless x == "_" do checkName pos x
    lower env none x v fun p => bindLet x p fun env' => lowerTail (env' ++ env) want body
  | .assert pos x text p body => do
    let spec ← checkGoal env { pos, name := x, text, expr := p }
    return .assert spec (← lowerTail env want body)
  | .cases pos xs ifNil head tail ifCons => do
    for x in [head, tail] do unless x == "_" do checkName pos x
    lower env none "xs" xs fun pxs => do
      let .list t := pxs.ty | err xs.pos s!"`match` needs a list, but this has type {pxs.ty.show}"
      let cn ← lowerTail env want ifNil
      let h ← fresh head
      let r ← fresh tail
      let cc ← lowerTail ((tail, .var r (.list t)) :: (head, .var h t) :: env) (some cn.resultTy) ifCons
      unless cn.resultTy == cc.resultTy do
        err ifCons.pos s!"expected type {cn.resultTy.show}, but this has type {cc.resultTy.show}"
      return .cases pxs cn h r cc
  | e => lower env want "r" e fun p => do
      if let some t := want then expectTy e.pos t p
      return .ret e.start p

private partial def Core.resultTy : Core → Ty
  | .ret _ p => p.ty
  | .call _ _ _ _ k | .letIn _ _ k | .assert _ k | .join _ _ _ k | .ite _ k _
  | .cases _ k _ _ _ => k.resultTy

end

private partial def Core.calls (f : String) : Core → Bool
  | .ret .. => false
  | .call _ _ (.routine sig) _ k => sig.name == f || k.calls f
  | .call _ _ _ _ k | .letIn _ _ k | .assert _ k => k.calls f
  | .ite _ a b | .cases _ a _ _ b | .join _ _ a b => a.calls f || b.calls f

private def checkNewName (pos : Pos) (x : String) : M Unit := do
  checkName pos x
  let s ← get
  if s.sigs.any (·.name == x) || s.predicates.any (·.name == x) then err pos s!"`{x}` is already defined"

private def checkParams (pos : Pos) (f : String) (ps : List (Pos × String × Ty)) : M (List (String × Ty)) := do
  if ps.isEmpty then err pos s!"`{f}` needs at least one parameter"
  let mut params := []
  for (pos, x, t) in ps do
    checkName pos x
    if params.any (fun (y, _) => y == x) then err pos s!"`{x}` is already a parameter"
    params := params ++ [(x, t)]
  return params

private def checkPredicate (p : Predicate) : M CheckedPredicate := do
  checkNewName p.pos p.name
  let params ← checkParams p.pos p.name p.params
  modify fun s => { s with used := params.map (·.1) }
  let body ← checkPure .predicate (params.map fun (x, t) => (x, .var x t)) none p.body
  expectTy p.body.pos .bool body
  return { name := p.name, params, body }

private def checkRoutine (sigs : List Signature) (predicates : List CheckedPredicate) (r : Routine) :
    Except SourceError CheckedRoutine := do
  let go : M CheckedRoutine := do
    checkNewName r.pos r.name
    -- The routine's own name is off limits for variables: the code has to refer to it.
    modify fun s => { s with used := ["result", r.name] ++ sigs.map (·.name) }
    let outside := (← get).used
    let params ← checkParams r.pos r.name r.params
    let mut renamed := []
    for (x, t) in params do renamed := renamed ++ [(x, ← fresh x, t)]
    let env : Env := renamed.map fun (x, y, t) => (x, .var y t)
    for (c, i) in r.requires.zipIdx do checkClauseName c ((r.requires.take i).map (·.name))
    let requires ← r.requires.mapM (checkSpec env)
    let ensures ← r.ensures.mapM (checkGoal (("result", .var "result" r.result) :: env))
    let decreases ← r.decreases.mapM fun c => do
      let p ← checkPure .contract env none c.expr
      expectTy c.expr.pos .int p
      return p
    let sig : Signature := { name := r.name, params := renamed.map (·.2), result := r.result,
                             requires, ensures, decreases }
    modify fun s => { s with sigs := sigs ++ [sig] }
    -- The parameters aren't in scope in the laws, which may use their names.
    let used := (← get).used
    modify fun s => { s with used := outside }
    let laws ← r.satisfies.mapM (checkGoal [] · .law)
    modify fun s => { s with used }
    let body ← lowerTail env (some r.result) r.body
    let recursive := body.calls r.name
    if recursive && decreases.isNone then
      err r.pos s!"`{r.name}` is recursive, so it needs a `decreases` clause"
    if !recursive && decreases.isSome then
      err r.pos s!"`{r.name}` isn't recursive, so it can't have a `decreases` clause"
    return { sig, pos := r.pos, decreasesPos := (r.decreases.map (·.pos)).getD r.pos, recursive,
             laws, body }
  (·.1) <$> go.run { sigs, predicates }

def checkFile (ds : List Decl) : Except SourceError CheckedFile := do
  let mut out : CheckedFile := {}
  for d in ds do
    let sigs := out.routines.map (·.sig)
    match d with
    | .routine r => out := { out with routines := out.routines ++ [← checkRoutine sigs out.predicates r] }
    | .predicate p =>
      let (p, _) ← (checkPredicate p).run { sigs, predicates := out.predicates }
      out := { out with predicates := out.predicates ++ [p] }
  return out

/-- Check an expression to be evaluated on its own. -/
def checkExpr (sigs : List Signature) (e : Expr) : Except SourceError (Core × Ty) := do
  let core ← (·.1) <$> (lowerTail [] none e).run { sigs, used := sigs.map (·.name) }
  return (core, core.resultTy)

end Leafel
