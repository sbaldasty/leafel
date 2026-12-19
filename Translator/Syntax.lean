/-! Source syntax: tokens, syntax trees and the parser. -/

namespace Leafel

structure Pos where
  line : Nat
  col : Nat
  deriving Inhabited, Repr, BEq

structure SourceError where
  pos : Pos
  message : String

inductive Ty where
  | int | bool | string
  | list (elem : Ty)
  /-- A function, of one or more parameters. `Int → Int → Int` takes two, and `Int → (Int → Int)`
  takes one and returns a function. The parameters hold no functions themselves. -/
  | fn (params : List Ty) (result : Ty)
  /-- A type parameter. -/
  | var (name : String)
  /-- A record type, declared earlier in the file, and what its type parameters stand for. -/
  | record (name : String) (args : List Ty)
  /-- A type that a Lean file defines, declared earlier, and what its type parameters stand
  for. Only contracts, laws and invariants can use it. -/
  | bridged (name : String) (args : List Ty)
  deriving Inhabited, BEq, Repr

/-- What a case of a `match` takes apart: a name for the value, or `_`, or one of its forms with
a pattern for each part, as in `[]`, `b :: a :: rest` or `Bin o (Num a) r`. The forms of a list
are `nil` and `cons`. -/
inductive Pattern where
  | name (pos : Pos) (x : String)
  | form (pos : Pos) (ctor : String) (parts : List Pattern)
  deriving Inhabited, BEq

def Pattern.pos : Pattern → Pos
  | name p _ | form p .. => p

def Pattern.isName : Pattern → Bool
  | name .. => true
  | form .. => false

/-- Does `p` match every value that `q` does? -/
partial def Pattern.covers : Pattern → Pattern → Bool
  | name .., _ => true
  | form _ c ps, form _ d qs => c == d && ps.length == qs.length && (ps.zip qs).all fun (p, q) => p.covers q
  | form .., name .. => false

/-- The names that the pattern gives to parts of the value. -/
partial def Pattern.names : Pattern → List (Pos × String)
  | name p x => if x == "_" then [] else [(p, x)]
  | form _ _ ps => ps.flatMap names

/-- The forms of variant types that the pattern names. -/
partial def Pattern.forms : Pattern → List String
  | name .. => []
  | form _ c ps => (if c == "nil" || c == "cons" then [] else [c]) ++ ps.flatMap forms

/-- A form, as source text, with `parts` as the text of its parts. -/
def formText (ctor : String) (parts : List String) : String :=
  let paren (s : String) := if s.contains ' ' then s!"({s})" else s
  match ctor, parts with
  | "nil", _ => "[]"
  | "cons", [x, rest] => s!"{if (x.splitOn " :: ").length > 1 then s!"({x})" else x} :: {rest}"
  | c, ps => " ".intercalate (c :: ps.map paren)

/-- The pattern as source text. -/
partial def Pattern.text : Pattern → String
  | name _ x => x
  | form _ c ps => formText c (ps.map text)

/-- A case of a `match`: what it takes apart, and what the case is. -/
structure Arm (α : Type) where
  pos : Pos
  pattern : Pattern
  body : α
  deriving Inhabited

/-- What the case `ctor` of a `match` on a value of type `t` looks like in the source, with
`vars` as the names of its parts. -/
def Ty.pattern (t : Ty) (ctor : String) (vars : List String) : String :=
  match t, ctor, vars with
  | .list _, "nil", _ => "[]"
  | .list _, _, [x, rest] => s!"{x} :: {rest}"
  | _, _, _ => " ".intercalate (ctor :: vars)

inductive Op where
  | add | sub | mul | div | mod | append | cons
  | eq | ne | lt | le | gt | ge | mem
  /-- `=` and `≠` between values whose type is a type parameter. -/
  | same | notSame
  | and | or | imp
  deriving Inhabited, BEq, Repr

/-- Expressions as written, before type checking. -/
inductive Expr where
  | ident (pos : Pos) (name : String)
  | int (pos : Pos) (value : Nat)
  | bool (pos : Pos) (value : Bool)
  | string (pos : Pos) (value : String)
  | list (pos : Pos) (elems : List Expr)
  | bin (pos : Pos) (op : Op) (a b : Expr)
  | not (pos : Pos) (a : Expr)
  | neg (pos : Pos) (a : Expr)
  | call (pos : Pos) (f : String) (args : List Expr)
  | ite (pos : Pos) (c a b : Expr)
  | letIn (pos : Pos) (x : String) (value body : Expr)
  | assert (pos : Pos) (name text : String) (p body : Expr)
  /-- A case may be left out if it can't happen, but not all of them. -/
  | cases (pos : Pos) (xs : Expr) (arms : List (Arm Expr))
  | quant (pos : Pos) (all : Bool) (x : String) (over : Ty ⊕ Expr) (body : Expr)
  /-- A new record, as in `Range { low := 1, high := 2 }`. -/
  | make (pos : Pos) (record : String) (fields : List (Pos × String × Expr))
  /-- A field of a record, as in `r.low`. `pos` is the field's name. -/
  | field (pos : Pos) (e : Expr) (name : String)
  /-- A copy of a record with some fields changed, as in `{ r with low := 3 }`. -/
  | update (pos : Pos) (e : Expr) (fields : List (Pos × String × Expr))
  /-- A call to a function that is a field, as in `o.le x y`. -/
  | apply (pos : Pos) (f : Expr) (args : List Expr)
  deriving Inhabited

def Expr.pos : Expr → Pos
  | ident p .. | int p .. | bool p .. | string p .. | list p .. | bin p .. | not p .. | neg p ..
  | call p .. | ite p .. | letIn p .. | assert p .. | cases p .. | quant p .. | make p .. | field p ..
  | update p .. | apply p .. => p

/-- Where the expression begins. (`pos` is the operator, for `a + b`.) -/
partial def Expr.start : Expr → Pos
  | bin _ _ a _ | field _ a _ | apply _ a _ => a.start
  | e => e.pos

/-- A contract clause, `name: expr`, with its source text for use in messages. -/
structure Clause where
  pos : Pos
  name : String := ""
  /-- A law's own type parameters. -/
  types : List (Pos × String) := []
  text : String
  expr : Expr
  deriving Inhabited

structure Routine where
  pos : Pos
  name : String
  /-- The type parameters. -/
  types : List (Pos × String)
  params : List (Pos × String × Ty)
  result : Ty
  resultPos : Pos
  requires : List Clause
  ensures : List Clause
  /-- The routine's laws. -/
  satisfies : List Clause
  body : Expr
  deriving Inhabited

/-- A named condition for use in laws. It never runs. -/
structure Predicate where
  pos : Pos
  name : String
  /-- The type parameters. -/
  types : List (Pos × String)
  params : List (Pos × String × Ty)
  body : Expr
  deriving Inhabited

/-- A record type. Every value of it satisfies its invariant: making one has to prove that. -/
structure Record where
  pos : Pos
  name : String
  /-- The type parameters. -/
  types : List (Pos × String)
  fields : List (Pos × String × Ty)
  invariant : List Clause
  deriving Inhabited

/-- A form of a variant type, as in `| Circle (r : Int)`: its constructor, its fields, and
an invariant about them. -/
structure Ctor where
  pos : Pos
  name : String
  fields : List (Pos × String × Ty)
  invariant : List Clause
  deriving Inhabited

/-- A variant type, whose values take one of several forms. -/
structure Variant where
  pos : Pos
  name : String
  /-- The type parameters. -/
  types : List (Pos × String)
  ctors : List Ctor
  deriving Inhabited

/-- A type that a Lean file defines. Only contracts, laws and invariants can use it. -/
structure LeanType where
  pos : Pos
  name : String
  /-- The type parameters. -/
  types : List (Pos × String)
  deriving Inhabited

/-- A predicate or a function that a Lean file defines, declared with its type in Leafel
types. It is used only in contracts, laws and invariants. -/
structure Bridged where
  pos : Pos
  name : String
  /-- The type parameters. -/
  types : List (Pos × String)
  params : List (Pos × String × Ty)
  /-- `none` for a predicate. -/
  result : Option Ty
  deriving Inhabited

inductive Decl where
  | routine (r : Routine)
  | predicate (p : Predicate)
  | record (r : Record)
  | variant (v : Variant)
  | bridged (b : Bridged)
  | leanType (t : LeanType)
  deriving Inhabited

/-! ## Tokens -/

inductive Tok where
  | ident (s : String) | int (n : Nat) | string (s : String) | sym (s : String) | eof
  deriving Inhabited, BEq

structure Token where
  tok : Tok
  pos : Pos
  /-- Does this token begin a line? -/
  first : Bool
  start : Nat
  stop : Nat
  deriving Inhabited

private def keywords := ["routine", "predicate", "function", "type", "record", "invariant", "requires", "ensures", "satisfies", "if", "then",
  "else", "let", "assert", "match", "with", "true", "false", "and", "or", "not", "in", "forall", "exists"]

/-- Longest first. Each ASCII spelling is turned into its Unicode equivalent. -/
private def symbols : List (String × String) := [
  ("==>", "→"), (":=", ":="), ("=>", "=>"), ("::", "::"), ("++", "++"), ("<=", "≤"), (">=", "≥"),
  ("!=", "≠"), ("->", "→"), ("≤", "≤"), ("≥", "≥"), ("≠", "≠"), ("→", "→"), ("∧", "∧"), ("∨", "∨"),
  ("¬", "¬"), ("∈", "∈"), ("∀", "∀"), ("∃", "∃"), (".", "."), ("(", "("), (")", ")"), ("[", "["), ("]", "]"), ("{", "{"), ("}", "}"),
  (",", ","), (";", ";"), (":", ":"), ("|", "|"), ("=", "="), ("<", "<"), (">", ">"), ("+", "+"),
  ("-", "-"), ("*", "*"), ("/", "/"), ("%", "%")]

private def wordSymbols : List (String × String) :=
  [("and", "∧"), ("or", "∨"), ("not", "¬"), ("in", "∈"), ("forall", "∀"), ("exists", "∃")]

private def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'

partial def tokenize (src : Array Char) : Except SourceError (Array Token) := do
  let mut toks : Array Token := #[]
  let mut i := 0
  let mut line := 1
  let mut lineStart := 0
  let mut first := true
  while i < src.size do
    let c := src[i]!
    let pos : Pos := ⟨line, i - lineStart + 1⟩
    if c == '\n' then
      i := i + 1; line := line + 1; lineStart := i; first := true
    else if c.isWhitespace then
      i := i + 1
    else if c == '-' && src[i + 1]? == some '-' then
      while i < src.size && src[i]! != '\n' do i := i + 1
    else
      let start := i
      let mut tok := Tok.eof
      if c.isDigit then
        let mut n := 0
        while i < src.size && src[i]!.isDigit do
          n := n * 10 + (src[i]!.toNat - '0'.toNat)
          i := i + 1
        tok := .int n
      else if isIdentStart c then
        while i < src.size && (isIdentStart src[i]! || src[i]!.isDigit) do i := i + 1
        let s := String.ofList (src.extract start i).toList
        tok := match wordSymbols.lookup s with
          | some sym => .sym sym
          | none => if keywords.contains s then .sym s else .ident s
      else if c == '"' then
        i := i + 1
        let mut s := ""
        while i < src.size && src[i]! != '"' && src[i]! != '\n' do
          if src[i]! == '\\' then
            i := i + 1
            match src[i]? with
            | some 'n' => s := s.push '\n'
            | some 't' => s := s.push '\t'
            | some '"' => s := s.push '"'
            | some '\\' => s := s.push '\\'
            | _ => throw ⟨⟨line, i - lineStart⟩, "unknown escape: use \\n, \\t, \\\" or \\\\"⟩
          else
            s := s.push src[i]!
          i := i + 1
        unless src[i]? == some '"' do throw ⟨pos, "this string is never closed"⟩
        i := i + 1
        tok := .string s
      else
        let found := symbols.find? fun (s, _) => (src.extract i (i + s.length)).toList == s.toList
        let some (s, canonical) := found | throw ⟨pos, s!"unexpected character '{c}'"⟩
        i := i + s.length
        tok := .sym canonical
      toks := toks.push { tok, pos, first, start, stop := i }
      first := false
  return toks.push { tok := .eof, pos := ⟨line, i - lineStart + 1⟩, first := true, start := i, stop := i }

/-! ## Parser -/

private structure Ctx where
  src : Array Char
  toks : Array Token
  /-- The columns of the cases of each `match` that we are inside. -/
  columns : List Nat := []
  /-- The type parameters in scope. -/
  types : List String := []
  /-- The records and variant types declared so far, and how many type parameters each has.
  `Option` is built in. -/
  records : List (String × Nat) := [("Option", 1)]
  /-- The same for the types from Lean. -/
  leanTypes : List (String × Nat) := []

private abbrev P := ReaderT Ctx (StateT Nat (Except SourceError))

private def peek : P Token := return (← read).toks[← get]?.getD (← read).toks.back!
private def advance : P Unit := modify (· + 1)

private def describe : Tok → String
  | .ident s | .sym s => s!"`{s}`"
  | .int n => s!"`{n}`"
  | .string _ => "a string"
  | .eof => "the end of the file"

private def failHere {α : Type} (wanted : String) : P α := do
  let t ← peek
  throw ⟨t.pos, s!"expected {wanted}, found {describe t.tok}"⟩

private def accept (s : String) : P Bool := do
  if (← peek).tok == .sym s then advance; return true else return false

private def expect (s : String) : P Unit := do
  unless ← accept s do failHere s!"`{s}`"

private def ident (what : String) : P (Pos × String) := do
  let t ← peek
  match t.tok with
  | .ident s => advance; return (t.pos, s)
  | _ => failHere what

/-- Is this the `name:` that begins a clause, or the `name {` that begins a law? -/
private def atName : P Bool := do
  let next := (← read).toks[(← get) + 1]?.map (·.tok)
  return (← peek).tok matches .ident _ && (next == some (.sym ":") || next == some (.sym "{"))

/-- Type parameters, as in `{T U}`. -/
private def typeParameters : P (List (Pos × String)) := do
  unless ← accept "{" do return []
  let mut types := [← ident "a type parameter"]
  while (← peek).tok != .sym "}" do types := types ++ [← ident "a type parameter or `}`"]
  advance
  return types

mutual

private partial def type : P Ty := do
  if ← accept "(" then
    let t ← paramType
    expect ")"
    return t
  match (← peek).tok with
  | .ident "Int" => advance; return .int
  | .ident "Bool" => advance; return .bool
  | .ident "String" => advance; return .string
  | .ident "List" => advance; return .list (← type)
  | .ident x =>
    if (← read).types.contains x then advance; return .var x
    let typeArgs (n : Nat) : P (List Ty) := do
      advance
      let mut args := []
      for _ in [0:n] do
        unless (← peek).tok matches .ident _ || (← peek).tok == .sym "(" do
          let plural := if n == 1 then "" else "s"
          failHere s!"a type: `{x}` takes {n} type{plural}, as in `{x} {" ".intercalate (List.replicate n "Int")}`"
        args := args ++ [← type]
      return args
    if let some n := (← read).records.lookup x then return .record x (← typeArgs n)
    if let some n := (← read).leanTypes.lookup x then return .bridged x (← typeArgs n)
    if x.front.isUpper then
      throw ⟨(← peek).pos, s!"unknown type `{x}` (a type parameter must be declared, as in `routine f \{{x}} ...`)"⟩
    failHere "a type (`Int`, `Bool`, `String`, `List ...` or a record)"
  | _ => failHere "a type (`Int`, `Bool`, `String`, `List ...` or a record)"

/-- A type that may be a function, as in `Int → Int → Bool`. -/
private partial def paramType : P Ty := do
  let mut ts := [← type]
  while ← accept "→" do ts := ts ++ [← type]
  match ts.getLast? with
  | some r => return if ts.length == 1 then r else .fn ts.dropLast r
  | none => return .int

end

/-- Binary operators: precedence, and whether they group to the right. -/
private def binary : String → Option (Op × Nat × Bool)
  | "→" => some (.imp, 1, true)
  | "∨" => some (.or, 2, true)
  | "∧" => some (.and, 3, true)
  | "=" => some (.eq, 5, false) | "≠" => some (.ne, 5, false) | "∈" => some (.mem, 5, false)
  | "<" => some (.lt, 5, false) | "≤" => some (.le, 5, false)
  | ">" => some (.gt, 5, false) | "≥" => some (.ge, 5, false)
  | "::" => some (.cons, 6, true) | "++" => some (.append, 6, true)
  | "+" => some (.add, 7, false) | "-" => some (.sub, 7, false)
  | "*" => some (.mul, 8, false) | "/" => some (.div, 8, false) | "%" => some (.mod, 8, false)
  | _ => none

private def startsAtom : Tok → Bool
  | .ident _ | .int _ | .string _ => true
  | .sym s => ["(", "[", "{", "true", "false"].contains s
  | .eof => false

/-- Can the token begin a part of a pattern? -/
private def startsPart : Tok → Bool
  | .ident _ | .sym "[" | .sym "(" => true
  | _ => false

/-- Why the case `q`, after `p`, can't be: `p` covers it. -/
private def coveredBy (p q : Pattern) : String :=
  let flat (p : Pattern) := match p with | .form _ _ ps => ps.all (·.isName) | _ => false
  match p, q with
  | .form _ c _, .form _ d _ =>
    if flat p && flat q && c == d then
      s!"there is already a case for `{match c with | "nil" => "[]" | "cons" => "x :: rest" | c => c}`"
    else s!"the case `{p.text}` already covers this one"
  | _, _ => s!"the case `{p.text}` already covers this one"

mutual

/-- An atom, and the fields taken from it, as in `r.low`. -/
private partial def atom : P Expr := do
  let mut e ← simpleAtom
  while (← peek).tok == .sym "." do
    advance
    let (pos, f) ← ident "the name of a field"
    e := .field pos e f
  return e

/-- `f := e, ...` and the closing `}`. -/
private partial def fieldValues : P (List (Pos × String × Expr)) := do
  if ← accept "}" then return []
  let mut out := []
  repeat
    let (pos, f) ← ident "the name of a field"
    expect ":="
    out := out ++ [(pos, f, ← expr)]
    unless ← accept "," do break
  expect "}"
  return out

private partial def simpleAtom : P Expr := do
  let t ← peek
  match t.tok with
  | .ident s =>
    advance
    if (← read).records.any (·.1 == s) && (← peek).tok == .sym "{" then
      advance
      return .make t.pos s (← fieldValues)
    return .ident t.pos s
  | .sym "{" =>
    advance
    let e ← expr
    expect "with"
    return .update t.pos e (← fieldValues)
  | .int n => advance; return .int t.pos n
  | .string s => advance; return .string t.pos s
  | .sym "true" => advance; return .bool t.pos true
  | .sym "false" => advance; return .bool t.pos false
  | .sym "(" =>
    advance
    let e ← expr
    expect ")"
    return e
  | .sym "[" =>
    advance
    if ← accept "]" then return .list t.pos []
    let mut elems := [← expr]
    while ← accept "," do elems := elems ++ [← expr]
    expect "]"
    return .list t.pos elems
  | _ => failHere "an expression"

private partial def operand : P Expr := do
  let t ← peek
  match t.tok with
  | .sym "¬" => advance; return .not t.pos (← exprAt 5)
  | .sym "-" => advance; return .neg t.pos (← exprAt 9)
  | .sym "if" =>
    advance
    let c ← expr
    expect "then"
    let a ← expr
    expect "else"
    return .ite t.pos c a (← expr)
  | .sym "let" =>
    advance
    let (_, x) ← ident "a variable name"
    expect ":="
    let v ← expr
    discard <| accept ";"
    return .letIn t.pos x v (← expr)
  | .sym "assert" =>
    advance
    let p ← namedClause
    discard <| accept ";"
    return .assert p.pos p.name p.text p.expr (← expr)
  | .sym "match" =>
    advance
    let xs ← expr
    expect "with"
    return .cases t.pos xs (← cases)
  | .sym "∀" | .sym "∃" =>
    advance
    let (_, x) ← ident "a variable name"
    let over ← if ← accept "∈" then Sum.inr <$> exprAt 6 else do expect ":"; Sum.inl <$> paramType
    expect ","
    return .quant t.pos (t.tok == .sym "∀") x over (← expr)
  | .ident f =>
    let head ← atom
    -- A function that is a field, as in `o.le x y`.
    if head matches .field .. then
      let mut args := []
      while startsAtom (← peek).tok && !(← peek).first do args := args ++ [← atom]
      return if args.isEmpty then head else .apply t.pos head args
    unless head matches .ident .. do return head
    -- Arguments stay on the line of the call, so that the line after
    -- `let x := f a` isn't taken for another argument.
    let mut args := []
    while startsAtom (← peek).tok && !(← peek).first do args := args ++ [← atom]
    return if args.isEmpty then .ident t.pos f else .call t.pos f args
  | _ => atom

/-- A pattern: parts joined by `::`, as in `b :: a :: rest`. -/
private partial def pattern (what : String) : P Pattern := do
  let head ← formPattern what
  if ← accept "::" then return .form head.pos "cons" [head, ← pattern "a pattern for the rest of the list"]
  return head

/-- A form with patterns for its parts, as in `Bin o (Num a) r`, or a part. -/
private partial def formPattern (what : String) : P Pattern := do
  let t ← peek
  if let .ident c := t.tok then
    if c.front.isUpper then
      advance
      let mut parts := []
      while startsPart (← peek).tok do parts := parts ++ [← partPattern "a pattern for a part, or `=>`"]
      return .form t.pos c parts
  partPattern what

/-- A name, `_`, a form without parts, a list such as `[]` or `[x, y]`, or a pattern in
parentheses. -/
private partial def partPattern (what : String) : P Pattern := do
  let t ← peek
  match t.tok with
  | .ident x => advance; return if x.front.isUpper then .form t.pos x [] else .name t.pos x
  | .sym "[" =>
    advance
    let mut elems := []
    unless ← accept "]" do
      elems := [← pattern "a pattern for an element"]
      while ← accept "," do elems := elems ++ [← pattern "a pattern for an element"]
      expect "]"
    return elems.foldr (init := .form t.pos "nil" []) fun e rest => .form e.pos "cons" [e, rest]
  | .sym "(" => advance; let p ← pattern "a pattern"; expect ")"; return p
  | _ => failHere what

/-- The cases of a `match`. One that begins a line belongs to the `match` whose cases
begin in that column. Any other belongs to the innermost `match` whose cases don't already
cover it. -/
private partial def cases : P (List (Arm Expr)) := do
  let outer := (← read).columns
  let start ← peek
  unless start.tok == .sym "|" do failHere "a case, such as `| [] => ...`"
  if start.first && outer.contains start.pos.col then
    throw ⟨start.pos, "this lines up with the cases of another `match`: indent it differently"⟩
  let inside {α : Type} : P α → P α := withReader fun c => { c with columns := start.pos.col :: outer }
  let mut arms := []
  repeat
    let bar ← peek
    unless bar.tok == .sym "|" do break
    if bar.first then
      if outer.contains bar.pos.col then break
      unless bar.pos.col == start.pos.col do
        throw ⟨bar.pos, "this case doesn't line up with the others of its `match`"⟩
    let here ← get
    advance
    let p ← pattern "`[]`, a form such as `Circle r`, or a name for the first element"
    if let some earlier := arms.find? (·.pattern.covers p) then
      if !bar.first && !outer.isEmpty then set here; break
      throw ⟨bar.pos, coveredBy earlier.pattern p⟩
    expect "=>"
    arms := arms ++ [{ pos := bar.pos, pattern := p, body := ← inside expr }]
  return arms

/-- Parse operators of at least the given precedence. -/
private partial def exprAt (min : Nat) : P Expr := do
  let mut lhs ← operand
  repeat
    let t ← peek
    let .sym s := t.tok | break
    let some (op, prec, right) := binary s | break
    if prec < min then break
    -- `-` at the start of a line is a negation, not a subtraction.
    if s == "-" && t.first then break
    advance
    lhs := .bin t.pos op lhs (← exprAt (if right then prec else prec + 1))
    if prec == 5 then
      if let .sym s := (← peek).tok then
        if (binary s).any (·.2.1 == 5) then
          throw ⟨(← peek).pos, "comparisons can't be chained: join them with `∧`"⟩
  return lhs

private partial def expr : P Expr := exprAt 0

/-- An expression along with its source text. -/
private partial def clause : P Clause := do
  let { pos, start, .. } ← peek
  let e ← expr
  let stop := (← read).toks[(← get) - 1]!.stop
  let words := (String.ofList ((← read).src.extract start stop).toList).split Char.isWhitespace
  let words := words.toList.map (·.toString) |>.filter (· != "")
  return { pos, text := " ".intercalate words, expr := e }

/-- A clause with a name. A law has type parameters of its own, and no others. -/
private partial def namedClause (law : Bool := false) : P Clause := do
  unless ← atName do
    throw ⟨(← peek).pos, "this needs a name, as in `positive: x > 0`"⟩
  let (pos, name) ← ident "a name"
  if !law && (← peek).tok == .sym "{" then throw ⟨(← peek).pos, "only a law can have type parameters"⟩
  let types ← typeParameters
  expect ":"
  let c ← if law then withReader ({ · with types := types.map (·.2) }) clause else clause
  let declared := if types.isEmpty then "" else s!" \{{" ".intercalate (types.map (·.2))}}"
  return { c with pos, name, types, text := s!"{name}{declared}: {c.text}" }

end

/-- `requires`, `ensures`, `satisfies` or `invariant`, and the clauses under it. -/
private def block (keyword : String) : P (List Clause) := do
  unless ← accept keyword do return []
  let law := keyword == "satisfies"
  let mut clauses := [← namedClause law]
  discard <| accept ";"
  while ← atName do
    clauses := clauses ++ [← namedClause law]
    discard <| accept ";"
  return clauses

private def parameters (type : P Ty) : P (List (Pos × String × Ty)) := do
  let mut params := []
  while ← accept "(" do
    let mut names := [← ident "a parameter name"]
    while (← peek).tok != .sym ":" do names := names ++ [← ident "a parameter name or `:`"]
    expect ":"
    let t ← type
    expect ")"
    params := params ++ names.map fun (p, x) => (p, x, t)
  return params

/-- `from Lean`, which takes the place of a body. -/
private def fromLean : P Bool := do
  unless (← peek).tok == .ident "from" do return false
  advance
  unless (← peek).tok == .ident "Lean" do failHere "`Lean`"
  advance
  return true

private def predicate : P (Predicate ⊕ Bridged) := do
  let pos := (← peek).pos
  expect "predicate"
  let (_, name) ← ident "a predicate name"
  let types ← typeParameters
  withReader ({ · with types := types.map (·.2) }) do
    let params ← parameters paramType
    if ← fromLean then return .inr { pos, name, types, params, result := none }
    unless ← accept ":=" do failHere "`:=` or `from Lean`"
    return .inl { pos, name, types, params, body := ← expr }

private def function : P Bridged := do
  let pos := (← peek).pos
  expect "function"
  let (_, name) ← ident "a function name"
  let types ← typeParameters
  withReader ({ · with types := types.map (·.2) }) do
    let params ← parameters paramType
    expect ":"
    let result ← type
    unless ← fromLean do failHere "`from Lean` (a function is defined in Lean)"
    return { pos, name, types, params, result := some result }

private def routine : P Routine := do
  let pos := (← peek).pos
  expect "routine"
  let (_, name) ← ident "a routine name"
  let types ← typeParameters
  withReader ({ · with types := types.map (·.2) }) do
  let params ← parameters paramType
  expect ":"
  let resultPos := (← peek).pos
  let result ← paramType
  let requires ← block "requires"
  let ensures ← block "ensures"
  let satisfies ← block "satisfies"
  unless ← accept ":=" do
    -- The likeliest mistake is another clause, without its name.
    let t ← peek
    if t.first && !(requires ++ ensures ++ satisfies).isEmpty && !(t.tok matches .sym _ | .eof) then
      throw ⟨t.pos, "this needs a name, as in `positive: x > 0`"⟩
    failHere "`requires`, `ensures`, `satisfies` (in that order, and once each) or `:=`"
  return { pos, name, types, params, result, resultPos, requires, ensures, satisfies, body := ← expr }

/-- A type from Lean, or a variant type and its forms. -/
private def typeDecl : P (LeanType ⊕ Variant) := do
  let pos := (← peek).pos
  expect "type"
  let (_, name) ← ident "a type name"
  let types ← typeParameters
  if ← fromLean then return .inl { pos, name, types }
  unless (← peek).tok == .sym "|" do failHere "`from Lean`, or the forms of the type, as in `| Circle (r : Int)`"
  -- The fields may be of this type.
  withReader (fun c => { c with types := types.map (·.2), records := c.records ++ [(name, types.length)] }) do
  let mut ctors := []
  while ← accept "|" do
    let (cpos, c) ← ident "the name of a form, as in `| Circle (r : Int)`"
    let fields ← parameters paramType
    let invariant ← block "invariant"
    ctors := ctors ++ [{ pos := cpos, name := c, fields, invariant }]
  return .inr { pos, name, types, ctors }

private def record : P Record := do
  let pos := (← peek).pos
  expect "record"
  let (_, name) ← ident "a record name"
  let types ← typeParameters
  withReader ({ · with types := types.map (·.2) }) do
  let mut fields := []
  while (← peek).tok matches .ident _ do
    let mut names := [← ident "a field name"]
    while (← peek).tok != .sym ":" do names := names ++ [← ident "a field name or `:`"]
    expect ":"
    let t ← withReader (fun c => { c with records := c.records ++ [(name, types.length)] }) paramType
    fields := fields ++ names.map fun (p, x) => (p, x, t)
  let invariant ← block "invariant"
  return { pos, name, types, fields, invariant }

private partial def decls : P (List Decl) := do
  match (← peek).tok with
  | .eof => return []
  | .sym "predicate" =>
    let d := match ← predicate with | .inl p => Decl.predicate p | .inr b => .bridged b
    return d :: (← decls)
  | .sym "function" => let b ← function; return .bridged b :: (← decls)
  | .sym "type" =>
    match ← typeDecl with
    | .inl t => return .leanType t :: (← withReader (fun c => { c with leanTypes := c.leanTypes ++ [(t.name, t.types.length)] }) decls)
    | .inr v => return .variant v :: (← withReader (fun c => { c with records := c.records ++ [(v.name, v.types.length)] }) decls)
  | .sym "routine" => let r ← routine; return .routine r :: (← decls)
  | .sym "record" =>
    let r ← record
    return .record r :: (← withReader (fun c => { c with records := c.records ++ [(r.name, r.types.length)] }) decls)
  | _ => failHere "`routine`, `predicate`, `function`, `type` or `record`"

/-- The types that the tokens declare, as records and variant types or as types from Lean, and
how many type parameters each has, so that a type can be used before it is declared. -/
private def declaredTypes (toks : Array Token) : List (String × Nat) × List (String × Nat) := Id.run do
  let mut records := []
  let mut leanTypes := []
  for i in [0:toks.size] do
    let t := toks[i]!
    unless t.first && (t.tok == .sym "record" || t.tok == .sym "type") do continue
    let Tok.ident name := (toks[i + 1]?.map (·.tok)).getD Tok.eof | continue
    let mut j := i + 2
    let mut n := 0
    if toks[j]?.map (·.tok) == some (.sym "{") then
      j := j + 1
      while toks[j]?.map (·.tok) matches some (Tok.ident _) do
        n := n + 1
        j := j + 1
      j := j + 1
    if t.tok == .sym "type" && toks[j]?.map (·.tok) == some (.ident "from") then leanTypes := leanTypes ++ [(name, n)]
    else records := records ++ [(name, n)]
  return (records, leanTypes)

def parseFile (src : String) : Except SourceError (List Decl) := do
  let src := src.toList.toArray
  let toks ← tokenize src
  let (records, leanTypes) := declaredTypes toks
  (·.1) <$> (decls.run { src, toks, records := ("Option", 1) :: records, leanTypes }).run 0

def parseExpr (src : String) (records : List (String × Nat) := []) : Except SourceError Expr := do
  let src := src.toList.toArray
  let whole : P Expr := do
    let e ← expr
    unless (← peek).tok == .eof do failHere "the end of the expression"
    return e
  (·.1) <$> (whole.run { src, toks := ← tokenize src, records }).run 0

end Leafel
