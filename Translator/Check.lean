import Translator.Guard
import Translator.Order

/-! Type checking, and lowering to `Core`. -/

namespace Leafel

private structure State where
  sigs : List Signature
  leanTypes : List CheckedLeanType := []
  bridged : List CheckedBridged := []
  predicates : List CheckedPredicate := []
  records : List CheckedRecord := []
  module : String
  /-- The routine being checked. -/
  self : String := ""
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
   allows decide div length measure mod pure result".splitOn " "

private def checkName (pos : Pos) (x : String) : M Unit := do
  if reserved.contains x then err pos s!"`{x}` is reserved: choose another name"
  if x.front.isUpper then err pos s!"`{x}` must start with a lowercase letter"
  if x.front == '_' then err pos s!"`{x}` must start with a letter"

/-- Names that Lean or the generated files give to facts about a routine. -/
private def isTakenByLean (x : String) : Bool :=
  ["proof", "sound", "lawful", "terminates", "eq_def", "eq_unfold", "congr_simp", "induct", "induct_unfolding", "mutual_induct",
   "fixpoint_induct", "partial_correctness", "fun_cases", "fun_cases_unfolding"].contains x ||
  ["eq_", "hcongr_", "match_"].any fun p =>
    x.startsWith p && x.length > p.length && (x.drop p.length).all Char.isDigit

private def checkClauseName (c : Clause) (others : List String) : M Unit := do
  checkName c.pos c.name
  if isTakenByLean c.name then err c.pos s!"`{c.name}` is reserved: choose another name"
  if others.contains c.name then err c.pos s!"there is already a clause named `{c.name}`"

/-- Lean's keywords that are Leafel's too, so `reserved` leaves them out. A name made
from a form's, as `let` from `Let`, can still be one. -/
private def sharedKeywords : List String :=
  ["if", "then", "else", "let", "match", "with", "in", "forall", "exists"]

/-- A name based on `x` that nothing else in the routine uses, and that isn't a keyword. -/
private def fresh (x : String) : M String := do
  let x := if x == "_" then "_unused" else x
  let used := (← get).used ++ sharedKeywords
  let rec go (fuel i : Nat) : String :=
    let y := s!"{x}_{i}"
    match fuel with
    | 0 => y
    | fuel + 1 => if used.contains y then go fuel (i + 1) else y
  let y := if used.contains x then go used.length 2 else x
  modify fun s => { s with used := y :: s.used }
  return y

private def expectTy (pos : Pos) (wanted : Ty) (e : Pure) : M Unit := do
  unless e.ty == wanted do err pos s!"expected type {wanted.show}, but this has type {e.ty.show}"

/-- Where an expression is. Only `code` runs. -/
private inductive Place where
  | code | contract | law | predicate
  deriving BEq

/-- Check that `e` can be a value in Lean, and not only a proposition. -/
private def expectValue (pos : Pos) (e : Pure) (what : String := "an argument") : M Unit := do
  e.checkValue (fnRecords (← get).records) pos what

/-- Check a declared type: a function can't take functions, yet. -/
private partial def checkTy (pos : Pos) : Ty → M Unit
  | .fn ps r => do
    for p in ps do
      if p.holdsFn [] then err pos s!"a function can't take functions as arguments, as `{(Ty.fn ps r).show}` would"
    checkTy pos r
  | .list t => checkTy pos t
  | .record _ args | .bridged _ args => args.forM (checkTy pos)
  | _ => pure ()

/-- How a function that is a field, as in `o.le`, is written: it is in scope under this name
while it is being called. -/
private def Expr.headText : Expr → String
  | .ident _ x => x
  | .field _ e f => s!"{e.headText}.{f}"
  | _ => "f"

private def mkBin (place : Place) (pos posA posB : Pos) (op : Op) (a b : Pure) : M Pure := do
  match op with
  | .add | .sub | .mul | .div | .mod | .lt | .le | .gt | .ge =>
    expectTy posA .int a; expectTy posB .int b
  | .and | .or | .imp => expectTy posA .bool a; expectTy posB .bool b
  | .eq | .ne => expectTy posB a.ty b
  | .append =>
    if a.ty matches .int | .bool | .var _ | .record .. then err pos s!"`++` joins strings or lists, not {a.ty.show}"
    expectTy posB a.ty b
  | .cons | .mem =>
    expectTy posB (.list a.ty) b
    expectValue posA a "in a list"
  | .same | .notSame => pure ()
  if place == .code && Pure.needsEquality (fnRecords (← get).records) op a b then
    if a.ty.holdsFn (fnRecords (← get).records) then
      err pos s!"code can't compare values of type {a.ty.show}, since functions can't be compared"
    let t := a.ty.element.show
    err pos s!"code can't compare values of type {t}, unless it is given a function such as `eq : {t} → {t} → Bool`"
  return match op, a.ty with
    | .eq, .var _ => .bin .same a b
    | .ne, .var _ => .bin .notSame a b
    | _, _ => .bin op a b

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
  | .apply .. => false
  | .ite _ c a b => isPure c && isPure a && isPure b
  | .letIn .. | .assert .. | .cases .. | .make .. | .update .. => false
  | .quant .. => true
  | .field _ e _ => isPure e

private def isEmptyList : Expr → Bool
  | .list _ [] => true
  | _ => false

/-- Is this a value whose type the context must settle, such as `[]`, or `Nothing` of a
generic variant type? -/
private def needsType (e : Expr) : M Bool := do
  if isEmptyList e then return true
  let .ident _ c := e | return false
  return (← get).records.any fun rd => !rd.types.isEmpty && rd.ctors.any fun f => f.name == c && f.fields.isEmpty

/-- What type an operand must have, given the other operand. Only `[]` and the like need this. -/
private def hintFrom (op : Op) (other : Ty) (otherIsLeft : Bool) : Option Ty :=
  match op, otherIsLeft with
  | .cons, true | .mem, true => some (.list other)
  | .cons, false | .mem, false => match other with | .list t => some t | _ => none
  | _, _ => some other

/-- Give the type parameters in `pattern` what they need for it to be the type of `e`. -/
private def bindTypes (pos : Pos) (τ : Types) (pattern : Ty) (e : Pure) : M Types := do
  let some τ := pattern.unify τ e.ty
    | err pos s!"expected type {(pattern.inst τ).show}, but this has type {e.ty.show}"
  return τ

/-- Is this an argument whose type can't be told yet, such as `[]` or a generic routine? -/
private def mustWait (env : Env) (τ : Types) (t : Ty) (a : Expr) : M Bool := do
  if (t.known τ).isSome then return false
  if ← needsType a then return true
  let .ident _ g := a | return false
  let s ← get
  return (env.lookup g).isNone &&
    (s.sigs.any (fun s => s.name == g && !s.types.isEmpty) || s.bridged.any (fun b => b.name == g && !b.types.isEmpty))

/-- The record that `e` must be, to take its field `f`, and the type of the field. -/
private def recordOf (pos : Pos) (e : Pure) (f : String) : M (CheckedRecord × Ty) := do
  let .record r args := e.ty | err pos s!"`{f}` is a field, but this has type {e.ty.show}, which isn't a record"
  let some rd := (← get).records.find? (·.name == r) | err pos s!"unknown record `{r}`"
  let some (_, t) := rd.fields.find? (·.1 == f) | err pos s!"`{r}` has no field `{f}`"
  return (rd, t.inst (rd.types.zip args))

/-- The variant type that has the form `c`, and the form. -/
private def findCtor (c : String) : M (Option (CheckedRecord × CheckedCtor)) := do
  return (← get).records.findSome? fun rd => (rd.ctors.find? (·.name == c)).map (rd, ·)

/-- Why `{ ... }` can't make a value of the variant type `rd`. -/
private def notRecord (rd : CheckedRecord) : String :=
  s!"`{rd.name}` isn't a record: its values are made by its forms, as in `{(rd.ctors.head?.map (·.name)).getD rd.name} ...`"

/-- What the type parameters of a record stand for, as far as `want` says. -/
private def recordTypes (rd : CheckedRecord) (want : Option Ty) : Types :=
  match want with
  | some (.record r args) => if r == rd.name then rd.types.zip args else []
  | _ => []

/-- What the type parameters of a record stand for, as far as `want` and the fields of `old`
that are kept say. -/
private def seedTypes (rd : CheckedRecord) (want : Option Ty) (fields : List (Pos × String × Expr))
    (old : Option Pure) : Types :=
  let τ := recordTypes rd want
  match (old.map (·.ty) : Option Ty) with
  | some (.record _ args) =>
    let τold := rd.types.zip args
    rd.fields.foldl (init := τ) fun τ (f, t) =>
      if fields.any (·.2.1 == f) then τ else (t.unify τ (t.inst τold)).getD τ
  | _ => τ

/-- Check the names of the fields given when making a record. -/
private def checkFieldNames (rd : CheckedRecord) (supplied : List (Pos × String × Expr)) : M Unit := do
  for ((p, f, _), i) in supplied.zipIdx do
    unless rd.fields.any (·.1 == f) do err p s!"`{rd.name}` has no field `{f}`"
    if (supplied.take i).any (·.2.1 == f) then err p s!"`{f}` is already given"

/-- The fields given when making a record, in the order they were declared, and what the type
parameters stand for. `old` supplies those not given, for a copy of a record, and the copy
may have different types. `τ` is what is known of them from elsewhere. -/
private def orderFields (pos : Pos) (rd : CheckedRecord) (τ : Types) (supplied : List (Pos × Pos × String × Pure))
    (old : Option Pure := none) : M (List Pure × List Ty) := do
  let mut τ := τ
  let mut out := []
  for (f, t) in rd.fields do
    match supplied.find? (·.2.2.1 == f), old with
    | some (p, _, _, v), _ =>
      τ ← bindTypes p τ t v
      out := out ++ [v]
    | none, some e =>
      let (_, u) ← recordOf pos e f
      let v := Pure.field e rd.name f u
      let some τ' := t.unify τ u
        | err pos s!"the field `{f}` of the copy would have type {(t.inst τ).show}, but it has type {u.show}"
      τ := τ'
      out := out ++ [v]
    | none, none => err pos s!"`{rd.name}` needs a value for its field `{f}`"
  let types ← rd.types.mapM fun x => match τ.lookup x with
    | some t => pure t
    | none => err pos s!"can't tell what `{x}` stands for in this `{rd.name}`"
  return (out, types)

/-- What the type parameters of a variant type stand for, in a value of the form `c`. -/
private def ctorTypes (pos : Pos) (rd : CheckedRecord) (c : CheckedCtor) (τ : Types) : M (List Ty) :=
  rd.types.mapM fun x => match τ.lookup x with
    | some t => pure t
    | none => err pos s!"can't tell what `{x}` stands for in this `{c.name}`"

/-- A routine as a value. If it is generic, `want` must say what its types stand for. -/
private def routineValue (place : Place) (pos : Pos) (sig : Signature) (want : Option Ty) : M Pure := do
  let g := sig.name
  if place == .predicate then
    err pos s!"predicates can't use routines such as `{g}`, but they can have functions as parameters"
  if g == (← get).self && place != .law then err pos s!"`{g}` can't be a value in its own body or contract"
  if sig.typeNames.isEmpty then return .routine g sig.ty
  let some τ := want.bind (sig.ty.unify [])
    | err pos s!"can't tell which types `{g}` is used with here"
  unless sig.typeNames.all (τ.lookup · |>.isSome) do err pos s!"can't tell which types `{g}` is used with here"
  return .routine g (sig.ty.inst τ)

/-- The type of a function from Lean, as a value. -/
private def leanFnTy (place : Place) (pos : Pos) (b : CheckedBridged) : M Ty := do
  let g := b.name
  if place == .code then
    err pos s!"`{g}` comes from Lean, so it can only be used in contracts, laws and invariants"
  let some result := b.result | err pos s!"`{g}` is a predicate and needs arguments"
  if b.params.isEmpty then err pos s!"`{g}` comes from Lean and needs arguments"
  if b.params.any (·.2 matches .fn ..) then err pos s!"`{g}` takes functions, so it can't be a value"
  return .fn (b.params.map (·.2)) result

/-- A function from Lean as a value. If it is generic, `want` must say what its types stand for. -/
private def leanValue (place : Place) (pos : Pos) (b : CheckedBridged) (want : Option Ty) : M Pure := do
  let ty ← leanFnTy place pos b
  if b.types.isEmpty then return .leanFn b.name ty false
  let some τ := want.bind (ty.unify [])
    | err pos s!"can't tell which types `{b.name}` is used with here"
  unless b.types.all (τ.lookup · |>.isSome) do err pos s!"can't tell which types `{b.name}` is used with here"
  return .leanFn b.name (ty.inst τ) true

/-- A case of a `match` while it is taken apart: patterns for the values still to look at,
what the names in its pattern stand for so far, and the case. `index` is its place in the
source. A part that the source doesn't name, because the case is `_` or a name for the whole
value, has the pattern `.name _ ""`. -/
private structure Row where
  pats : List Pattern
  bound : Env
  arm : Arm Expr
  index : Nat

/-- How a `match` is checked: in code, or in a contract, law or predicate. -/
private structure Matching (β : Type) where
  /-- The `match`. -/
  pos : Pos
  /-- Check a case's body, where `bound` says what the names in its pattern stand for, given
  the type of the cases before it (`want`), if `seen`, or else the type expected. -/
  check (bound : Env) (want : Option Ty) (seen : Bool) (body : Expr) : M (β × Ty)
  /-- A form that no case is for, as source text: in code, it can't happen. -/
  missing (of : Ty) (ctor : String) (text : String) (ty : Ty) : M β
  /-- Whether the names of the parts can be used again once a case is done. -/
  reuseNames : Bool
  cases (xs : Pure) (arms : List (Case β)) : β

/-- What a `match` has found out so far: the type of its cases, whether one has been checked,
and which cases are used. -/
private structure Found where
  want : Option Ty
  seen : Bool := false
  used : List Nat := []

/-- Check that `p` is a form of a value of type `t` that has forms `forms`, with as many parts. -/
private def checkForm (pos : Pos) (t : Ty) (forms : List (String × List (String × Ty))) (p : Pattern) : M Unit := do
  let .form _ c ps := p | return
  let some parts := forms.lookup c | match t with
    | .list _ => err pos "this is a list, so its cases are `[]` and `x :: rest`"
    | t => err pos s!"`{t.show}` has no form `{if c == "cons" then p.text else formText c []}`: its forms are {", ".intercalate (forms.map fun (c, _) => s!"`{c}`")}"
  unless ps.length == parts.length do
    err pos s!"`{c}` has {parts.length} part(s), but this case names {ps.length}"

/-- Compile the cases of a `match` on `xs` into a `match` on one value at a time, with a case for
each of its forms, in the order of `Ty.ctors`: a pattern for a part becomes a `match` on that
part. Each row has a pattern for each of `xs`. `frame` writes a pattern for all of the `match`,
given patterns for `xs`. At the top (`split`), the `match` is on the first value even if no case
looks at it. -/
private partial def compileMatch {β : Type} [Inhabited β] (m : Matching β) (frame : List String → String)
    (xs : List Pure) (rows : List Row) (found : Found) (split := false) : M (β × Found) := do
  let some row := rows.head? | err m.pos "`match` needs at least one case"
  match xs with
  | [] =>
    let (b, ty) ← m.check row.bound found.want found.seen row.arm.body
    return (b, { want := some ty, seen := true, used := row.index :: found.used })
  | x :: rest =>
    let bind (p : Pattern) (bound : Env) := match p with
      | .name _ y => if y == "_" || y == "" then bound else (y, x) :: bound
      | _ => bound
    -- If the first case takes nothing apart, it is the one; and if no case looks at `x`, nor
    -- does the `match`.
    if !split && (row.pats.all (·.isName) || rows.all (·.pats.head!.isName)) then
      if row.pats.all (·.isName) then
        let bound := (row.pats.zip xs).foldl (init := row.bound) fun bound (p, x) => match p with
          | .name _ y => if y == "_" || y == "" then bound else (y, x) :: bound
          | _ => bound
        return ← compileMatch m frame [] [{ row with pats := [], bound }] found
      return ← compileMatch m (fun ts => frame ("_" :: ts)) rest
        (rows.map fun r => { r with pats := r.pats.tail!, bound := bind r.pats.head! r.bound }) found
    let forms := x.ty.ctors (← get).records
    for r in rows do
      let p := r.pats.head!
      if forms.isEmpty && !p.isName then
        err p.pos s!"`{p.text}` is a pattern for a list or a variant type, but this part has type {x.ty.show}"
      checkForm (if split then r.arm.pos else p.pos) x.ty forms p
    let mut found := found
    let mut out : List (String × Case β) := []
    let mut absent := []
    for (ctor, parts) in forms do
      -- The cases for this form, with patterns for its parts in place of the one for `x`.
      let these := rows.filterMap fun r => match r.pats.head! with
        | .form _ c ps => if c == ctor then some { r with pats := ps ++ r.pats.tail! } else none
        | .name p y => some { r with pats := parts.map (fun _ => .name p "") ++ r.pats.tail!, bound := bind (.name p y) r.bound }
      let some first := these.head? | absent := absent ++ [(ctor, parts)]; continue
      -- Parts take the names that the first case gives them, or else those of the form.
      let names := (first.pats.zip parts).map fun
        | (.name _ y, _) => if y == "" then none else some y
        | _ => none
      let names := (names.zip parts).map fun (y, (part, _)) => y.getD part
      let used := (← get).used
      let ys ← names.mapM fresh
      let vars := ys.zip (parts.map (·.2))
      let frame' := fun ts => frame (formText ctor (ts.take parts.length) :: ts.drop parts.length)
      let (b, found') ← compileMatch m frame' (vars.map (fun (y, t) => Pure.var y t) ++ rest) these found
      found := found'
      if m.reuseNames then modify fun s => { s with used }
      out := out ++ [(ctor, { ctor, vars, body := b })]
    for (ctor, parts) in absent do
      let used := (← get).used
      let ys ← parts.mapM (fresh ·.1)
      modify fun s => { s with used }
      let text := frame (formText ctor (parts.map (·.1)) :: rest.map fun _ => "_")
      let b ← m.missing x.ty ctor text (found.want.getD .bool)
      out := out ++ [(ctor, { ctor, vars := ys.zip (parts.map (·.2)), body := b })]
    let arms := forms.filterMap fun (ctor, _) => out.lookup ctor
    return (m.cases x arms, found)

/-- Compile the cases of a `match` on `xs`, after checking that it can take `xs` apart, and
that each case is used. -/
private def matchOn {β : Type} [Inhabited β] (m : Matching β) (xsPos : Pos) (xs : Pure) (arms : List (Arm Expr))
    (want : Option Ty) : M β := do
  for a in arms do
    let names := a.pattern.names
    for (_, x) in names do checkName m.pos x
    for ((p, x), i) in names.zipIdx do
      if (names.take i).any (·.2 == x) then err p s!"`{x}` names two parts of this case"
  if (xs.ty.ctors (← get).records).isEmpty then
    err xsPos s!"`match` needs a list or a variant type, but this has type {xs.ty.show}"
  let rows := arms.zipIdx.map fun (a, i) => { pats := [a.pattern], bound := [], arm := a, index := i : Row }
  let (b, found) ← compileMatch m (fun ts => ts.head!) [xs] rows { want } (split := true)
  for (a, i) in arms.zipIdx do
    unless found.used.contains i do
      match a.pattern with
      | .name _ x => err a.pos s!"every form already has a case, so `{x}` would never be used"
      | _ => err a.pos "the cases before this one cover it, so it would never be used"
  return b

mutual

/-- Check an expression that can't fail. Outside of code, division is the total
mathematical function and quantifiers may range over a whole type. -/
private partial def checkPure (place : Place) (env : Env) (want : Option Ty) : Expr → M Pure
  | .ident pos x => do
    if let some e := env.lookup x then return e
    if (← get).predicates.any (·.name == x) then err pos s!"`{x}` is a predicate and needs arguments"
    if let some b := (← get).bridged.find? (·.name == x) then return ← leanValue place pos b want
    if let some sig := (← get).sigs.find? (·.name == x) then return ← routineValue place pos sig want
    if let some (rd, c) ← findCtor x then return ← checkCtor place env want pos rd c []
    if x == "result" then err pos "`result` can only be used in `ensures`"
    if x == "allows" then err pos "`allows` needs a function, as in `allows f` or `allows f x`"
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
      expectValue e.pos p "in a list"
      elem := some p.ty
      out := out ++ [p]
    match elem with
    | some t => return .list t out
    | none => err pos "can't tell what type of list `[]` is here"
  | .bin pos op a b => do
    let want := match op with | .append | .cons => want | _ => none
    if ← needsType a then
      let pb ← checkPure place env want b
      let pa ← checkPure place env (hintFrom op pb.ty false) a
      mkBin place pos a.pos b.pos op pa pb
    else
      let wantA := match op, want with
        | .cons, some (.list t) => some t
        | .cons, _ => none
        | _, w => w
      let pa ← checkPure place env wantA a
      let pb ← checkPure place env (hintFrom op pa.ty true) b
      mkBin place pos a.pos b.pos op pa pb
  | .not _ a => do
    let p ← checkPure place env none a
    expectTy a.pos .bool p
    return .not p
  | .neg _ a => do
    let p ← checkPure place env none a
    expectTy a.pos .int p
    return .neg p
  | .call pos f args => do
    if f == "allows" then return ← checkAllows place env pos args
    if let some (rd, c) ← findCtor f then return ← checkCtor place env want pos rd c args
    unless f == "length" do return ← checkApp place env want pos f args
    let [a] := args | err pos "`length` takes one argument"
    let p ← checkPure place env none a
    let .list _ := p.ty | err a.pos s!"`length` needs a list, but this has type {p.ty.show}"
    return .length p
  | .ite _ c a b => do
    let pc ← checkPure place env none c
    expectTy c.pos .bool pc
    expectValue c.pos pc "what `if` tests"
    let pa ← checkPure place env want a
    let pb ← checkPure place env (some pa.ty) b
    expectTy b.pos pa.ty pb
    for (e, p) in [(a, pa), (b, pb)] do expectValue e.pos p "a branch of `if`"
    return .ite pc pa pb
  | .make pos r fields => do
    let some rd := (← get).records.find? (·.name == r) | err pos s!"unknown record `{r}`"
    if rd.isVariant then err pos (notRecord rd)
    checkFields place env want pos rd fields none
  | .field pos e f => do
    let pe ← checkPure place env none e
    let (rd, t) ← recordOf pos pe f
    return .field pe rd.name f t
  | .update pos e fields => do
    let pe ← checkPure place env none e
    let .record r _ := pe.ty | err e.pos s!"expected a record, but this has type {pe.ty.show}"
    let some rd := (← get).records.find? (·.name == r) | err pos s!"unknown record `{r}`"
    checkFields place env want pos rd fields pe
  | .quant pos all x over body => do
    checkName pos x
    let (over, t) ← match over with
      | .inl t =>
        if place == .code then err pos "a quantifier over a whole type can only be used in a contract"
        checkTy pos t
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
    -- Only valid values count, as with the parameters of a routine.
    let p := match over, t.validity (← get).records (.var y t) with
      | .inl _, some v => .bin (if all then .imp else .and) v p
      | _, _ => p
    return .quant all y over p
  | .apply pos f args => do
    let pf ← checkPure place env none f
    unless pf.ty matches .fn .. do err f.pos s!"this has type {pf.ty.show}, which isn't a function"
    checkApp place ((f.headText, pf) :: env) want pos f.headText args
  | .cases pos xs arms => do
    let pxs ← checkPure place env none xs
    expectValue xs.pos pxs "what `match` takes apart"
    -- There is no value for a case that is left out, unlike in code, where it can't happen.
    matchOn {
      pos, reuseNames := true
      check := fun bound want _ body => do
        let p ← checkPure place (bound ++ env) want body
        if let some t := want then expectTy body.pos t p
        return (p, p.ty)
      missing := fun _ _ text _ =>
        err pos s!"a `match` outside of code needs a case for each form, and `{text}` has none"
      cases := fun xs arms => .cases xs arms true } xs.pos pxs arms want
  | .letIn pos .. | .assert pos .. =>
    err pos "`let` and `assert` can't be used in a contract"

/-- Check the fields of a new record, or of a copy of `old`. Fields such as `[]` come last,
because the others may settle their types. -/
private partial def checkFields (place : Place) (env : Env) (want : Option Ty) (pos : Pos) (rd : CheckedRecord)
    (fields : List (Pos × String × Expr)) (old : Option Pure) : M Pure := do
  checkFieldNames rd fields
  let mut τ := seedTypes rd want fields old
  let mut out := []
  for last in [false, true] do
    for (p, f, e) in fields do
      if (← needsType e) != last then continue
      let t := (rd.fields.lookup f).getD .int
      let v ← checkPure place env (t.known τ) e
      τ ← bindTypes e.pos τ t v
      expectValue e.pos v "a field"
      out := out ++ [(e.pos, p, f, v)]
  let (es, types) ← orderFields pos rd τ out old
  return .make rd.name none types es

/-- Check a value of a variant type, as in `Circle 3`, made with the form `c` of `rd`. -/
private partial def checkCtor (place : Place) (env : Env) (want : Option Ty) (pos : Pos) (rd : CheckedRecord)
    (c : CheckedCtor) (args : List Expr) : M Pure := do
  unless args.length == c.fields.length do
    err pos s!"`{c.name}` takes {c.fields.length} argument(s), but is given {args.length}"
  let mut τ := recordTypes rd want
  let mut out : Array (Option Pure) := args.toArray.map fun _ => none
  -- Arguments such as `[]` come last, because the others may settle their types.
  for last in [false, true] do
    for ((a, (_, t)), i) in (args.zip c.fields).zipIdx do
      if (← needsType a) != last then continue
      let v ← checkPure place env (t.known τ) a
      τ ← bindTypes a.pos τ t v
      expectValue a.pos v
      out := out.set! i (some v)
  return .make rd.name (some c.name) (← ctorTypes pos rd c τ) (out.toList.filterMap id)

/-- Check `allows f x`, that the function `f` is defined at `x`, or `allows f`, that it is
defined at every valid argument. -/
private partial def checkAllows (place : Place) (env : Env) (pos : Pos) (args : List Expr) : M Pure := do
  if place == .code then err pos "`allows` can only be used in contracts, laws, invariants and predicates"
  let f :: rest := args | err pos "`allows` needs a function, as in `allows f` or `allows f x`"
  -- A field, as in `allows o.le`, is in scope under its own name.
  let (env, f) ← match f with
    | .field .. => do pure (((f.headText, ← checkPure place env none f) :: env), Expr.ident f.pos f.headText)
    | _ => pure (env, f)
  let .ident fpos g := f | err f.pos "expected the name of a function"
  let s ← get
  let lean := if (env.lookup g).isNone then s.bridged.find? (·.name == g) else none
  if !rest.isEmpty then
    match ← checkApp place env none pos g rest, lean with
    | .app f _ args _, _ => return .allows f args
    | .bridged _ args (some t), some b =>
      let ty ← leanFnTy place fpos b
      let f := Pure.leanFn g (ty.inst ((ty.unify [] (.fn (args.map (·.ty)) t)).getD [])) false
      return (f.allowing args).expand s.records s.predicates
    | _, _ => err fpos s!"`{g}` isn't a function"
  let fn ← match env.lookup g, lean with
    | some e, _ => if e.ty matches .fn .. then pure e else err fpos s!"`{g}` isn't a function"
    | none, some b =>
      unless b.types.isEmpty do err fpos s!"can't tell which types `{g}` is used with here: give it arguments"
      leanValue place fpos b none
    | none, none =>
      match if place == .predicate then none else s.sigs.find? (·.name == g) with
      | none => err fpos s!"unknown function `{g}`"
      | some sig =>
        if g == s.self && place == .contract then err fpos s!"`{g}` can't be used in its own contract"
        unless sig.typeNames.isEmpty do err fpos s!"can't tell which types `{g}` is used with here: give it arguments"
        pure (Pure.routine g sig.ty)
  -- Every valid argument, as a quantifier over the parameters' types would say.
  let xs := fn.ty.uncurry.1.zipIdx.map fun (t, i) => (s!"a'{i + 1}", t)
  let body := (fn.allowing (xs.map fun (x, t) => .var x t)).expand s.records s.predicates
  return xs.foldr (init := body) fun (x, t) b =>
    .quant true x (.inl t) (match t.validity s.records (.var x t) with | some v => .bin .imp v b | none => b)

/-- Check an argument that has to be a function of type `t`. -/
private partial def checkFunction (place : Place) (env : Env) (τ : Types) (t : Ty) (a : Expr) :
    M (Pure × Types) := do
  let .ident pos g := a | do
    let p ← checkPure place env (t.known τ) a
    return (p, ← bindTypes a.pos τ t p)
  if let some e := env.lookup g then return (e, ← bindTypes pos τ t e)
  let s ← get
  -- A routine or a function from Lean: its type, its type parameters, and it as a value.
  let (declared, typeNames, value) ← match s.bridged.find? (·.name == g) with
    | some b => do
      let ty ← leanFnTy place pos b
      pure (ty, b.types, fun ty => Pure.leanFn g ty !b.types.isEmpty)
    | none => do
      if g == s.self && place != .law then err pos s!"`{g}` can't be a value in its own body or contract"
      let some sig := if place == .predicate then none else s.sigs.find? (·.name == g)
        | err pos s!"expected the name of a function of type {(t.inst τ).show}"
      pure (sig.ty, sig.typeNames, (Pure.routine g ·))
  -- Find out what the type parameters stand for, from what is known of `t`.
  let (ps, r) := t.uncurry
  let (gs, gr) := declared.uncurry
  let mismatch {α : Type} : M α := err pos s!"expected type {(t.inst τ).show}, but this has type {declared.show}"
  unless ps.length == gs.length do mismatch
  let mut σ : Types := []
  for (p, q) in (ps ++ [r]).zip (gs ++ [gr]) do
    if let some u := p.known τ then
      let some σ' := q.unify σ u | mismatch
      σ := σ'
  unless typeNames.all (σ.lookup · |>.isSome) do err pos s!"can't tell which types `{g}` is used with here"
  let f := value (declared.inst σ)
  return (f, ← bindTypes pos τ t f)

/-- Check the use of a function or a predicate. -/
private partial def checkApp (place : Place) (env : Env) (want : Option Ty) (pos : Pos) (f : String) (args : List Expr) :
    M Pure := do
  if let some g := env.lookup f then
    if let .fn params result := g.ty then
      if place == .code then err pos s!"a quantifier can't call functions such as `{f}`, except in a contract"
      return g.applied result (← checkArgs (Ty.rigid params) params).1 pos
  if let some p := (← get).predicates.find? (·.name == f) then
    if place == .code then err pos s!"`{f}` is a predicate, so it can't be used in code"
    let s ← get
    return (Pure.holds f (← checkArgs [] (p.params.map (·.2))).1).expand s.records s.predicates
  if let some b := (← get).bridged.find? (·.name == f) then
    if place == .code then err pos s!"`{f}` comes from Lean, so it can only be used in contracts, laws and invariants"
    let τ := match want, b.result with
      | some w, some r => (r.unify [] w).getD []
      | _, _ => []
    let (args, τ) ← checkArgs τ (b.params.map (·.2))
    -- Each function comes with its domain, which the Lean definition can't see otherwise.
    let args ← args.flatMapM fun a => do
      if a.ty matches .fn .. then return [a, ← domain a] else return [a]
    return .bridged f args (b.result.map (·.inst τ))
  match place with
  | .code => err pos s!"a quantifier can't call routines such as `{f}`, except in a contract"
  | .predicate =>
    if (← get).sigs.any (·.name == f) then
      err pos s!"predicates can't call routines such as `{f}`, but they can have functions as parameters"
    err pos s!"unknown function or predicate `{f}`"
  | .contract =>
    let s ← get
    let some sig := if f == s.self then none else s.sigs.find? (·.name == f)
      | err pos (if f == s.self then s!"a contract can't call its own routine, `{f}`" else s!"unknown routine or predicate `{f}`")
    call sig
  | .law =>
    let some sig := (← get).sigs.find? (·.name == f)
      | err pos s!"unknown routine or predicate `{f}`"
    call sig
where
  /-- The arguments that the function `g` is defined for: those that are valid, and, if it is
  a routine, those that meet its `requires`, or if it comes from Lean, those at which its
  result is valid. -/
  domain (g : Pure) : M Pure := do
    let s ← get
    let params := g.ty.uncurry.1
    let xs := params.zipIdx.map fun (t, i) => (s!"x'{i + 1}", t)
    let vars := xs.map fun (x, t) => Pure.var x t
    let valid := xs.filterMap fun (x, t) => t.validity s.records (.var x t)
    let requires := match g with
      | .routine f ty => match s.sigs.find? (·.name == f) with
        | some sig =>
          let sig := sig.instExpand s.records s.predicates ((sig.ty.unify [] ty).getD [])
          sig.requires.map (·.prop.subst ((sig.params.map (·.1)).zip vars))
        | none => []
      -- A function from Lean is defined where its result is valid.
      | .leanFn .. => match g.allowing vars with | .bool true => [] | p => [p]
      | _ => []
    let parts := valid ++ requires
    let body := match parts.getLast? with
      | some last => parts.dropLast.foldr (Pure.bin .and) last
      | none => .bool true
    return .lam xs (body.expand s.records s.predicates)
  call (sig : Signature) : M Pure := do
    let (args, τ) ← checkArgs ((want.bind (sig.result.unify [])).getD []) (sig.params.map (·.2))
    let sig := sig.instTypes τ
    return .app (.routine sig.name sig.ty) sig.result args pos
  checkArgs (τ : Types) (params : List Ty) : M (List Pure × Types) := do
    unless args.length == params.length do
      err pos s!"`{f}` takes {params.length} argument(s), but is given {args.length}"
    let mut τ := τ
    let mut out : Array (Option Pure) := args.toArray.map fun _ => none
    -- Arguments such as `[]` come last, because the others may settle their types.
    for last in [false, true] do
      for ((a, t), i) in (args.zip params).zipIdx do
        if out[i]!.isSome || (!last && (← mustWait env τ t a)) then continue
        if t matches .fn .. && a matches .ident .. then
          let (p, τ') ← checkFunction place env τ t a
          τ := τ'; out := out.set! i (some p)
        else
          let p ← checkPure place env (t.known τ) a
          τ ← bindTypes a.pos τ t p
          expectValue a.pos p
          out := out.set! i (some p)
    return (out.toList.filterMap id, τ)

end

/-- Check the names of some type parameters. -/
private def checkTypeNames (types : List (Pos × String)) : M (List String) := do
  let module := (← get).module
  let mut out := []
  for (pos, x) in types do
    unless x.front.isUpper do err pos s!"`{x}` must start with a capital letter, because it is a type"
    -- The generated files rely on these.
    if (module :: "Int Bool String List Nat Type Prop Sort True False Leafel Predicate Bridge Nonempty Option Unit Except Valid".splitOn " ").contains x then
      err pos s!"`{x}` is reserved: choose another name"
    if out.contains x then err pos s!"`{x}` is already a type parameter"
    if (← get).records.any (·.name == x) then err pos s!"`{x}` is a record: choose another name"
    if (← get).leanTypes.any (·.name == x) then err pos s!"`{x}` is a type from Lean: choose another name"
    out := out ++ [x]
  return out

/-- Check a clause, given what is `known` about the variables in scope. -/
private def checkSpec (env : Env) (c : Clause) (place : Place := .contract) (known : List Spec := []) : M Spec := do
  let types ← checkTypeNames c.types
  let p ← checkPure place env none c.expr
  expectTy c.expr.pos .bool p
  -- A law holds for all types, and so do the calls in it.
  let close (p : Pure) := if types.isEmpty then p else .forallTypes types p
  let spec : Spec := { pos := c.pos, name := c.name, text := c.text, prop := close p }
  if !p.calls then return spec
  let s ← get
  let (prop, duties) ← guardCalls { sigs := s.sigs, records := s.records, predicates := s.predicates }
    (known.flatMap (·.prop.conjuncts)) p
  return { spec with prop := close prop, duties := duties.map fun d => { d with prop := close d.prop } }

/-- Check a clause that names a theorem about the routine. -/
private def checkGoal (env : Env) (c : Clause) (place : Place := .contract) (known : List Spec := []) : M Spec := do
  checkClauseName c (← get).clauses
  modify fun s => { s with clauses := c.name :: s.clauses }
  checkSpec env c place known

mutual

/-- Lower `e`, then carry on with its value. `name` is what to call the value. -/
private partial def lower (env : Env) (want : Option Ty) (name : String) (e : Expr)
    (k : Pure → M Core) : M Core := do
  if isPure e then return ← k (← checkPure .code env want e)
  match e with
  | .list pos es => do
    let elem := match want with | some (.list t) => some t | _ => none
    lowerElems env elem es fun ps => do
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
    if f == "allows" then err pos "`allows` can only be used in contracts, laws, invariants and predicates"
    if f == "length" then
      let [a] := args | err pos "`length` takes one argument"
      return ← lower env none "r" a fun p => do
        let .list _ := p.ty | err a.pos s!"`length` needs a list, but this has type {p.ty.show}"
        k (.length p)
    if let some (rd, c) ← findCtor f then
      unless args.length == c.fields.length do
        err pos s!"`{c.name}` takes {c.fields.length} argument(s), but is given {args.length}"
      return ← lowerArgs env (recordTypes rd want) (args.zip (c.fields.map (·.2))) fun ps τ => do
        let types ← ctorTypes pos rd c τ
        let x ← fresh (if name == "r" then c.name.decapitalize else name)
        return .make pos x rd.name (some c.name) types ps (← k (.var x (.record rd.name types)))
    if let some (.var g t@(.fn params result)) := env.lookup f then
      unless args.length == params.length do
        err pos s!"`{f}` takes {params.length} argument(s), but is given {args.length}"
      return ← lowerArgs env (Ty.rigid params) (args.zip params) fun ps _ => do
        let x ← fresh name
        return .call pos x (.param g t result) ps (← k (.var x result))
    if (← get).predicates.any (·.name == f) then err pos s!"`{f}` is a predicate, so it can't be used in code"
    if (← get).bridged.any (·.name == f) then
      err pos s!"`{f}` comes from Lean, so it can only be used in contracts, laws and invariants"
    let some sig := (← get).sigs.find? (·.name == f)
      | err pos s!"unknown routine `{f}`"
    unless args.length == sig.params.length do
      err pos s!"`{f}` takes {sig.params.length} argument(s), but is given {args.length}"
    -- A routine can only call itself with the types it was given.
    let τ := if f == (← get).self then Ty.rigid sig.types else (want.bind (sig.result.unify [])).getD []
    lowerArgs env τ (args.zip (sig.params.map (·.2))) fun ps τ => do
      let s ← get
      let sig := sig.instExpand s.records s.predicates τ
      let x ← fresh name
      return .call pos x (.routine sig) ps (← k (.var x sig.result))
  -- A function that is a field: name it, then call it.
  | .apply pos f args => lower env none "f" f fun p => do
    unless p.ty matches .fn .. do err f.pos s!"this has type {p.ty.show}, which isn't a function"
    let y ← fresh p.fnName
    return .letIn y p (← lower ((f.headText, .var y p.ty) :: env) want name (.call pos f.headText args) k)
  | .letIn pos x v body => do
    unless x == "_" do checkName pos x
    lower env none x v fun p => bindLet x p fun env' => lower (env' ++ env) want name body k
  | .assert pos x text p body => do
    let spec ← checkGoal env { pos, name := x, text, expr := p }
    return .assert spec (← lower env want name body k)
  | .field pos e f => lower env none "r" e fun p => do
    let (rd, t) ← recordOf pos p f
    k (.field p rd.name f t)
  | .make pos r fields => do
    let some rd := (← get).records.find? (·.name == r) | err pos s!"unknown record `{r}`"
    if rd.isVariant then err pos (notRecord rd)
    makeRecord pos rd fields none
  | .update pos e fields => lower env none "r" e fun old => do
    let .record r _ := old.ty | err e.pos s!"expected a record, but this has type {old.ty.show}"
    let some rd := (← get).records.find? (·.name == r) | err pos s!"unknown record `{r}`"
    makeRecord pos rd fields old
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
      let p ← mkBin .code pos a.pos b.pos op pa pb
      unless canFail do return ← k p
      let x ← fresh name
      return .call pos x (if op == .div then .div else .mod) [pa, pb] (← k (.var x .int))
  /-- Make a record, evaluating the fields in the order they are written. -/
  makeRecord (pos : Pos) (rd : CheckedRecord) (fields : List (Pos × String × Expr)) (old : Option Pure) : M Core := do
    checkFieldNames rd fields
    let τ := seedTypes rd want fields old
    lowerArgs env τ (fields.map fun (_, f, e) => (e, (rd.fields.lookup f).getD .int)) fun vs τ => do
      let supplied := (fields.zip vs).map fun ((p, f, e), v) => (e.pos, p, f, v)
      let (args, types) ← orderFields pos rd τ supplied old
      let x ← fresh (if name == "r" then rd.name.decapitalize else name)
      return .make pos x rd.name none types args (← k (.var x (.record rd.name types)))

private partial def bindLet (x : String) (p : Pure) (k : Env → M Core) : M Core := do
  if let .var .. := p then return ← k [(x, p)]
  let y ← fresh x
  return .letIn y p (← k [(x, .var y p.ty)])

/-- Lower the elements of a list. Each settles the type of those after it, for `[]` and the like. -/
private partial def lowerElems (env : Env) (elem : Option Ty) (es : List Expr) (k : List Pure → M Core) : M Core :=
  match es with
  | [] => k []
  | e :: es => lower env elem "r" e fun p => lowerElems env (elem.orElse fun _ => some p.ty) es fun ps => k (p :: ps)

private partial def lowerAll (env : Env) (es : List (Expr × Option Ty)) (k : List Pure → M Core) :
    M Core :=
  match es with
  | [] => k []
  | (e, want) :: es => lower env want "r" e fun p => lowerAll env es fun ps => k (p :: ps)

/-- Lower the arguments of a call, and find out what the type parameters of its routine
stand for. Arguments such as `[]` come last, because the others may settle their types.
That doesn't change the order of any steps, since those arguments have none. -/
private partial def lowerArgs (env : Env) (τ : Types) (args : List (Expr × Ty)) (k : List Pure → Types → M Core) :
    M Core :=
  go false τ args.zipIdx [] []
where
  go (last : Bool) (τ : Types) (todo later : List ((Expr × Ty) × Nat)) (done : List (Nat × Pure)) : M Core :=
    match todo with
    | [] =>
      if later.isEmpty then k ((done.mergeSort (·.1 ≤ ·.1)).map (·.2)) τ else go true τ later [] done
    | ((a, t), i) :: todo => do
      if !last && (← mustWait env τ t a) then return ← go last τ todo (later ++ [((a, t), i)]) done
      if t matches .fn .. && a matches .ident .. then
        let (p, τ) ← checkFunction .code env τ t a
        return ← go last τ todo later ((i, p) :: done)
      lower env (t.known τ) "r" a fun p => do go last (← bindTypes a.pos τ t p) todo later ((i, p) :: done)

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
  | .cases pos xs arms => do
    lower env none "xs" xs fun pxs => do
      matchOn {
        pos, reuseNames := false
        check := fun bound want seen body => do
          let c ← lowerTail (bound ++ env) want body
          if seen then if let some t := want then
            unless t == c.resultTy do
              err body.pos s!"expected type {t.show}, but this has type {c.resultTy.show}"
          return (c, c.resultTy)
        missing := fun t ctor _ ty => return .omitted pos t ctor ty
        cases := fun xs arms => .cases xs arms } xs.pos pxs arms want
  | e => lower env want "r" e fun p => do
      if let some t := want then expectTy e.pos t p
      return .ret e.start p

private partial def Core.resultTy : Core → Ty
  | .ret _ p => p.ty
  | .omitted _ _ _ t => t
  | .call _ _ _ _ k | .letIn _ _ k | .assert _ k | .join _ _ _ k | .ite _ k _ | .make _ _ _ _ _ _ k => k.resultTy
  | .cases _ (a :: _) => a.body.resultTy
  | .cases _ [] => .bool

end

private def Core.calls (f : String) (c : Core) : Bool :=
  c.steps.any fun | .call _ _ (.routine sig) _ _ => sig.name == f | _ => false

private def checkNewName (pos : Pos) (x : String) : M Unit := do
  checkName pos x
  let s ← get
  if s.sigs.any (·.name == x) || s.predicates.any (·.name == x) || s.bridged.any (·.name == x) then
    err pos s!"`{x}` is already defined"

/-- Check some type parameters. The arguments must settle what they stand for. -/
private def checkTypes (f : String) (types : List (Pos × String)) (params : List (Pos × String × Ty)) : M (List String) := do
  let names ← checkTypeNames types
  for (pos, x) in types do
    unless params.any (·.2.2.vars.contains x) do err pos s!"`{f}` needs a parameter whose type mentions `{x}`"
  return names

private def checkParams (pos : Pos) (f : String) (ps : List (Pos × String × Ty)) : M (List (String × Ty)) := do
  if ps.isEmpty then err pos s!"`{f}` needs at least one parameter"
  let mut params := []
  for (pos, x, t) in ps do
    checkName pos x
    checkTy pos t
    if params.any (fun (y, _) => y == x) then err pos s!"`{x}` is already a parameter"
    params := params ++ [(x, t)]
  return params

/-- Where a predicate uses itself in `e`: for each use, the positions of the arguments that are
parts of the parameter in the same position, which `match` took apart. `parts` says which
parameter each part comes from. -/
private partial def recursion (p : String) (params : List String) (parts : List (String × Nat)) : Pure → List (List Nat)
  | .holds q args =>
    let here := (args.zipIdx.filter fun (a, i) => match a with
      | .var y _ => parts.lookup y == some i
      | _ => false).map (·.2)
    (if q == p then [here] else []) ++ args.flatMap (recursion p params parts)
  | .cases xs arms n =>
    let from_ := match xs with
      | .var x _ => (params.idxOf? x).orElse fun _ => parts.lookup x
      | _ => none
    recursion p params parts xs ++ arms.flatMap fun a =>
      recursion p params ((match from_ with | some i => a.vars.map (·.1, i) | none => []) ++ parts) a.body
  | e => e.children.flatMap (recursion p params parts)

private def checkPredicate (p : Predicate) : M CheckedPredicate := do
  checkNewName p.pos p.name
  let types ← checkTypes p.name p.types p.params
  let params ← checkParams p.pos p.name p.params
  modify fun s => { s with used := params.map (·.1) }
  -- It may use itself.
  let self : CheckedPredicate := { name := p.name, types, params, body := .bool true }
  modify fun s => { s with predicates := s.predicates ++ [self] }
  let body ← checkPure .predicate (params.map fun (x, t) => (x, .var x t)) none p.body
  modify fun s => { s with predicates := s.predicates.filter (·.name != p.name) }
  expectTy p.body.pos .bool body
  let uses := recursion p.name (params.map (·.1)) [] body
  let recursive := !uses.isEmpty
  if recursive then
    if params.any (·.2 matches .fn ..) then
      err p.pos s!"`{p.name}` uses itself, so it can't have functions as parameters"
    -- Lean then sees that it is defined, by structural recursion.
    let common := (List.range params.length).filter fun i => uses.all (·.contains i)
    if common.isEmpty then
      err p.pos s!"`{p.name}` uses itself, so each use must be on a part of the same parameter, taken apart by `match`, as `below l k` is in `match t with | Node l v r => below l k`"
  return { name := p.name, types, params, body, recursive }

/-- A predicate or function that a Lean file defines. Only its type is checked here: Lean
checks that the definition has that type when it builds the theorems. -/
private def checkBridged (b : Bridged) : M CheckedBridged := do
  checkNewName b.pos b.name
  let types ← checkTypes b.name b.types b.params
  let params ← checkParams b.pos b.name b.params
  -- Lean takes a function as a function, with its domain. Anything else that holds one would
  -- hold it as a value, which the declared Lean type can't say.
  for (pos, _, t) in b.params do
    let inner := match t with | .fn ps r => r :: ps | t => [t]
    if inner.any (·.holdsFn []) then err pos s!"something from Lean can take a function, but not `{t.show}`"
  if let some r := b.result then
    if r.holdsFn [] then err b.pos s!"something from Lean can't return a function"
  return { pos := b.pos, name := b.name, types, params, result := b.result }

/-- Check that code doesn't need a value of a type from Lean. -/
private def checkRuns (pos : Pos) (t : Ty) : M Unit := do
  if let some x := t.leanName then
    err pos s!"`{x}` comes from Lean, so it can only be used in contracts, laws and invariants"

/-- Is this name a type already, or a form of one? -/
private def typeTaken (s : State) (x : String) : Bool :=
  -- A built-in type's name is reserved, which `checkTypeName` says.
  s.records.any (fun rd => (rd.name == x && !rd.builtin) || rd.ctors.any (·.name == x)) || s.leanTypes.any (·.name == x)

/-- A type that a Lean file defines. Lean checks, when it builds the theorems, that there is
one, and that it has a value. -/
private def checkLeanType (t : LeanType) : M CheckedLeanType := do
  let s ← get
  unless t.name.front.isUpper do err t.pos s!"`{t.name}` must start with a capital letter, because it is a type"
  -- The parser reads these as Leafel's own, and the theorems name things `Bridge.f`.
  if ["Int", "Bool", "String", "List", "Bridge"].contains t.name then
    err t.pos s!"`{t.name}` is reserved: choose another name"
  if typeTaken s t.name then err t.pos s!"`{t.name}` is already defined"
  for (pos, x) in t.types do
    if x == t.name then err pos s!"`{x}` is the name of the type: choose another name"
  return { pos := t.pos, name := t.name, types := ← checkTypeNames t.types }

/-- Names that Lean gives to things about a structure, which fields can't have. -/
private def structureNames : List String :=
  "mk rd recOn casesOn noConfusion noConfusionType below brecOn ibelow binductionOn ctorIdx toCtorIdx inj injEq ext ext_iff eta".splitOn " "

/-- Check the name of a new record or variant type. -/
private def checkTypeName (pos : Pos) (x : String) : M Unit := do
  let s ← get
  if typeTaken s x then err pos s!"`{x}` is already defined"
  unless x.front.isUpper do err pos s!"`{x}` must start with a capital letter, because it is a type"
  if (s.module :: "Int Bool String List Nat Type Prop Sort True False Leafel Predicate Bridge Nonempty Option Unit Except Valid".splitOn " ").contains x then
    err pos s!"`{x}` is reserved: choose another name"

private def checkRecord (r : Record) : M CheckedRecord := do
  let s ← get
  checkTypeName r.pos r.name
  if r.fields.isEmpty then err r.pos s!"`{r.name}` needs at least one field"
  for (pos, x) in r.types do
    if x == r.name then err pos s!"`{x}` is the name of the record: choose another name"
  let types ← checkTypeNames r.types
  for (pos, x) in r.types do
    unless r.fields.any (·.2.2.vars.contains x) do err pos s!"`{r.name}` needs a field whose type mentions `{x}`"
  let mut fields := []
  for (pos, f, t) in r.fields do
    checkName pos f
    if structureNames.contains f then err pos s!"`{f}` is reserved: choose another name"
    if fields.any (·.1 == f) then err pos s!"`{f}` is already a field"
    if t.records.contains r.name then err pos s!"`{r.name}` can't contain itself"
    checkRuns pos t
    checkTy pos t
    fields := fields ++ [(f, t)]
  modify fun s => { s with used := fields.map (·.1) }
  let env : Env := fields.map fun (f, t) => (f, .var f t)
  let mut invariant := []
  for c in r.invariant do
    checkClauseName c (invariant.map (·.name))
    invariant := invariant ++ [← checkSpec env c]
  return { name := r.name, pos := r.pos, types, fields, invariant, after := s.sigs.length,
           holdsFn := fields.any (·.2.holdsFn (fnRecords s.records)) }

/-- Check a variant type and its forms. The invariant of each form is about its fields. -/
private def checkVariant (v : Variant) : M CheckedRecord := do
  let s ← get
  checkTypeName v.pos v.name
  for (pos, x) in v.types do
    if x == v.name then err pos s!"`{x}` is the name of the type: choose another name"
  let types ← checkTypeNames v.types
  for (pos, x) in v.types do
    unless v.ctors.any (·.fields.any (·.2.2.vars.contains x)) do
      err pos s!"`{v.name}` needs a field whose type mentions `{x}`"
  let self := Ty.record v.name (types.map .var)
  let mut ctors : List CheckedCtor := []
  for c in v.ctors do
    unless c.name.front.isUpper do err c.pos s!"`{c.name}` must start with a capital letter, because it is a form of a type"
    if ctors.any (·.name == c.name) then err c.pos s!"`{c.name}` is already a form of `{v.name}`"
    if c.name != v.name && typeTaken s c.name then err c.pos s!"`{c.name}` is already defined"
    let mut fields := []
    for (pos, f, t) in c.fields do
      checkName pos f
      if fields.any (·.1 == f) then err pos s!"`{f}` is already a field of `{c.name}`"
      -- Lean's lemmas about a type that contains itself inside another, as in
      -- `List Tree`, are harder to use, so that isn't supported yet.
      if t != self && t != .list self && t.records.contains v.name then
        err pos s!"`{v.name}` can contain itself only as a field of type `{self.show}` or `{(Ty.list self).show}`"
      checkRuns pos t
      checkTy pos t
      fields := fields ++ [(f, t)]
    if fields.isEmpty && !c.invariant.isEmpty then
      err c.invariant.head!.pos s!"`{c.name}` has no fields, so it can't have an invariant"
    modify fun s => { s with used := fields.map (·.1) }
    let env : Env := fields.map fun (f, t) => (f, .var f t)
    let mut invariant := []
    for cl in c.invariant do
      checkClauseName cl (invariant.map (·.name))
      invariant := invariant ++ [← checkSpec env cl]
    ctors := ctors ++ [{ name := c.name, fields, invariant }]
  let recursive := ctors.any (·.fields.any fun (_, t) => t == self || t == .list self)
  -- Otherwise it would have no values. A list can be empty.
  if recursive && ctors.all (·.fields.any (·.2 == self)) then
    err v.pos s!"`{v.name}` needs a form that doesn't contain a `{v.name}`"
  return { name := v.name, pos := v.pos, types, fields := [], invariant := [], after := s.sigs.length, ctors, recursive,
           holdsFn := ctors.any (·.fields.any (·.2.holdsFn (fnRecords s.records))) }

private def checkRoutine (module : String) (sigs : List Signature) (leanTypes : List CheckedLeanType)
    (bridged : List CheckedBridged) (predicates : List CheckedPredicate) (records : List CheckedRecord) (r : Routine) :
    Except SourceError CheckedRoutine := do
  let go : M CheckedRoutine := do
    checkNewName r.pos r.name
    -- The routine's own name is off limits for variables: the code has to refer to it.
    modify fun s => { s with used := ["result", r.name] ++ sigs.map (·.name) }
    let outside := (← get).used
    let types ← checkTypes r.name r.types r.params
    let params ← checkParams r.pos r.name r.params
    for (pos, _, t) in r.params do checkRuns pos t
    checkRuns r.resultPos r.result
    checkTy r.resultPos r.result
    let mut renamed := []
    for (x, t) in params do renamed := renamed ++ [(x, ← fresh x, t)]
    let env : Env := renamed.map fun (x, y, t) => (x, .var y t)
    for (c, i) in r.requires.zipIdx do checkClauseName c ((r.requires.take i).map (·.name))
    let requires ← r.requires.mapM (checkSpec env)
    -- A function parameter must be defined at every valid argument, unless `requires` says
    -- where it must be, with `allows`.
    let mut implicit := []
    for (pos, x, t) in r.params do
      let some (.var y _) := env.lookup x | continue
      unless t matches .fn .. do continue
      if requires.any (·.prop.subterms.any fun | .allows (.var z _) _ => z == y | _ => false) then continue
      implicit := implicit ++ [← checkSpec env { pos, name := s!"allows'{x}", text := s!"allows {x}",
                                                 expr := .call pos "allows" [.ident pos x] }]
    let requires := implicit ++ requires
    let ensures ← r.ensures.mapM (checkGoal (("result", .var "result" r.result) :: env) · (known := requires))
    let sig : Signature := { name := r.name, types := types.map .var, params := renamed.map (·.2), result := r.result,
                             requires, ensures }
    modify fun s => { s with sigs := sigs ++ [sig] }
    -- The parameters aren't in scope in the laws, which may use their names.
    let used := (← get).used
    modify fun s => { s with used := outside }
    let laws ← r.satisfies.mapM (checkGoal [] · .law)
    modify fun s => { s with used }
    let body ← lowerTail env (some r.result) r.body
    return { sig, pos := r.pos, recursive := body.calls r.name, laws, body }
  (·.1) <$> go.run { sigs, leanTypes, bridged, predicates, records, module, self := r.name }

def checkFile (module : String) (ds : List Decl) : Except SourceError CheckedFile := do
  let mut out : CheckedFile := { records := [optionRecord] }
  -- A record or variant type is checked twice: first without its invariants, so that what they
  -- use can use its fields or forms, and then with them.
  let noInvariant : Decl → Decl
    | .record r => .record { r with invariant := [] }
    | .variant v => .variant { v with ctors := v.ctors.map ({ · with invariant := [] }) }
    | d => d
  for (step, index) in (← orderDecls ds).zipIdx do
    let sigs := out.routines.map (·.sig)
    if step.invariant then
      let state : State := { sigs, module, leanTypes := out.leanTypes, bridged := out.bridged, predicates := out.predicates,
                             records := out.records.filter (·.name != step.decl.name) }
      let checked ← match step.decl with
        | .record r => (·.1) <$> (checkRecord r).run state
        | .variant v => (·.1) <$> (checkVariant v).run state
        | _ => continue
      out := { out with records := out.records.map fun rd => if rd.name != checked.name then rd else
        { checked with after := rd.after, index := rd.index, invariantAfter := sigs.length, invariantIndex := index } }
      continue
    let d := noInvariant step.decl
    let sigs := out.routines.map (·.sig)
    let state : State := { sigs, module, leanTypes := out.leanTypes, bridged := out.bridged, predicates := out.predicates,
                           records := out.records }
    match d with
    | .routine r =>
      out := { out with
        routines := out.routines ++ [← checkRoutine module sigs out.leanTypes out.bridged out.predicates out.records r] }
    | .leanType t =>
      let (t, _) ← (checkLeanType t).run state
      out := { out with leanTypes := out.leanTypes ++ [t] }
    | .bridged b =>
      let (b, _) ← (checkBridged b).run state
      out := { out with bridged := out.bridged ++ [b] }
    | .predicate p =>
      let (p, _) ← (checkPredicate p).run state
      out := { out with predicates := out.predicates ++ [{ p with after := sigs.length, index }] }
    | .record r =>
      let (r, _) ← (checkRecord r).run state
      out := { out with records := out.records ++ [{ r with index }] }
    | .variant v =>
      let (v, _) ← (checkVariant v).run state
      out := { out with records := out.records ++ [{ v with index }] }
  return out

/-- Check an expression to be evaluated on its own. -/
def checkExpr (sigs : List Signature) (records : List CheckedRecord) (e : Expr) : Except SourceError (Core × Ty) := do
  let core ← (·.1) <$> (lowerTail [] none e).run { sigs, records, module := "", used := sigs.map (·.name) }
  return (core, core.resultTy)

end Leafel
