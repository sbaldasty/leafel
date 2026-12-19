# Leafel

A small language with Eiffel-style contracts that translates to Lean. Programs run
without any proofs. The theorems that would make them correct are written out
separately, and so are the proofs.

```
routine gcd (a b : Int) : Int
  requires
    nonnegative: a ≥ 0 ∧ b ≥ 0
    not_both_zero: a > 0 ∨ b > 0
  ensures
    positive: result > 0
    divides_a: a % result = 0
    divides_b: b % result = 0
  := if b = 0 then a else gcd b (a % b)
```

A routine can also have laws, which relate several calls, and parameters that are functions
or types:

```
predicate transitive {T} (f : T → T → Bool) :=
  ∀ x : T, ∀ y : T, ∀ z : T, f x y ∧ f y z → f x z

predicate total {T} (f : T → T → Bool) := ∀ x : T, ∀ y : T, f x y ∨ f y x

routine le (a b : Int) : Bool
  satisfies
    transitive: transitive le
    total: total le
  := a ≤ b

routine best {T} (f : T → T → Bool) (xs : List T) : T
  requires
    order: transitive f ∧ total f
    nonempty: xs ≠ []
  ensures
    upper_bound: ∀ x ∈ xs, f x result
  ...
```

Calling `best le xs` requires a proof that `le` is an order, and its laws say so.

A record can have an invariant, which every value of it satisfies:

```
record Range
  low : Int
  high : Int
  invariant
    ordered: low ≤ high

routine widen (r : Range) (d : Int) : Range
  requires
    nonnegative: d ≥ 0
  := { r with low := r.low - d, high := r.high + d }
```

`widen` can count on `r.low ≤ r.high`, and has to show it of the range it makes.

## A project

`examples/demo` is one. All of this belongs in its repository:

| Path | Contents | Written by |
| --- | --- | --- |
| `src/Demo.leafel` | Source code | you |
| `Generated/Demo/Code.lean` | The program in Lean, with no proofs | `leafel gen` |
| `Generated/Demo/Theorems.lean` | Statements to prove, and nothing else | `leafel gen` |
| `Generated/Demo/Soundness.lean` | Proof that those theorems make the code correct | `leafel gen` |
| `Proofs/Demo.lean` | Proofs of the theorems | `leafel prove` and you |
| `Bridge/Demo.lean` | Definitions from Lean, if the source uses any | you, from a start by `leafel gen` |

## Commands

Build the tool with `lake build`, which puts it at `.lake/build/bin/leafel`. Then,
from the root of a project:

```
leafel gen                       translate src/*.leafel to Lean
leafel eval Demo "gcd 48 36"     evaluate an expression; nothing has to be proved
leafel prove                     try to prove whatever has no proof yet
leafel status [--json]           show what is proved and what isn't
leafel verify                    check the generated files and all the proofs
```

`lake build Generated.Demo.Code:c` compiles the program to C.

`status --json` is for editors, and never changes the project's files.

## Theorems and proofs

Every clause has a name, and the theorems take their names from the clauses:

| Theorem | Says that |
| --- | --- |
| `Demo.gcd.divides_a` | `gcd` ensures `divides_a`, whichever branch it takes |
| `Demo.gcd.calls_gcd.nonnegative` | every call to `gcd` inside `gcd` meets its `nonnegative` |
| `Demo.gcd.calls_mod.nonzero` | every `%` inside `gcd` has a nonzero divisor (`calls_div` for `/`) |
| `Demo.best.omits.nil` | the case `[]`, which a `match` in `best` omits, is impossible (`omits.cons` for `x :: rest`) |
| `Demo.widen.makes_Range.ordered` | every `Range` that `widen` makes satisfies `ordered` |
| `Demo.Scores.calls_largest.nonempty` | every call to `largest` in the invariant of `Scores` meets its `nonempty` |
| `Demo.le.transitive` | `le` satisfies its law `transitive` |
| `Demo.gcd.terminates` | some measure of the arguments gets smaller whenever `gcd` calls itself |

One theorem covers every path through the routine, so adding a branch or a call doesn't
rename anything. The proof of `Demo.gcd.divides_a` is called `Demo.gcd.divides_a.proof`.

`leafel_auto` proves a theorem outright or fails. `leafel_paths` splits it into its paths,
proves the easy ones and leaves you the rest, so a proof that starts with it survives
changes to the easy paths. Refer to facts by what they say, as in `‹r = a % b›`. See the
end of `examples/demo/Proofs/Demo.lean`.

Where `grind` alone fails, `leafel_auto` tries induction, which a law about a routine that
calls itself usually needs: `leafel_induction` chooses a variable of a type that contains
itself, such as a list or a tree, that the routine takes apart, and proves the law for every
value of the others. In each case, `leafel_cases` simplifies with every fact and splits by
the forms of what a `match` is on, innermost first. All three laws in `examples/calc` are
proved this way. By hand, `leafel_split` names the variables as the theorem does, and
`leafel_induction e` chooses `e`.

## The language

- Types: `Int`, `Bool`, `String`, `List T`, `Option T`, records, variant types and functions, such as `Int → Int`. Type errors are reported at once, and
  a program with type errors doesn't run. Anything finer is a contract: there are no
  natural numbers, only `requires n ≥ 0`.
- Declarations can come in any order: each routine, predicate and type can use any other.
  What can't happen is a circle, such as `f` calling `g` while `g` calls `f`, or `f`'s contract
  calling `g` while `g`'s calls `f`: each routine is proved knowing only the contracts of
  the others, so none could be proved first. A routine can call itself.
- Expressions: `if`, `let x := e`, `match xs with | [] => a | x :: rest => b`,
  `assert name: p`, and calls such as `gcd a (b - 1)`. A call's arguments stay on its line.
- A `match` can omit a case that is impossible, which then has to be proved. Cases on
  separate lines must line up. On one line, a case belongs to the innermost `match` whose
  cases don't already cover it. A last case `_ => e` is the case of every form that has none
  of its own.
- A case can take apart the parts of a form too, as in `| b :: a :: rest => ...`,
  `| Bin o (Num a) r => ...`, `| Some x :: _ => ...` or `| [x] => ...`. The first case that
  fits is the one, so `| [x] => a | _ => b` is `a` for a list of one. A case that the cases
  before it cover is an error. The theorems see a `match` for each part that a case takes
  apart, so the case `[]` that `| _ :: y :: _ => y` leaves out of the list after the first
  element is omitted, and has to be proved impossible, like any other.
- Contracts, laws and predicates can use `match` too, as in
  `ensures a: match result with | None => true | Some x => x > 0`, with a case for every form.
  A call in a case may rely on which form the value has there,
  as in `match m with | Just v => half v | Nothing => 0`, where `half` requires `v ≥ 0`.
  Theorems write it with the type's function `cases'`, as in `Maybe.cases' m 0 (fun v => half v)`,
  which `grind` unfolds.
- `requires`, `ensures` and `satisfies` each take one or more `name: condition` clauses, on separate
  lines or separated by `;`. A name has to be unique only within its own block, except that
  `assert`, `ensures` and `satisfies` share their names.
- `requires` must be proved at every call, and `ensures` on every path through the body.
  A caller knows only the contract and the laws of what it calls, never the body.
- Contracts may call other routines, as in `∀ x ∈ xs, le x result`, but not their own. Those calls
  must be allowed too, which the `calls_` theorems cover.
- A recursive routine must terminate, but the source doesn't say why. Its `terminates`
  theorem asks for a `measure` of its arguments, a natural number, that gets smaller
  whenever it calls itself. `leafel_auto` tries the length of a list argument, the lengths
  of all of them together, an integer argument, and the distance from an integer argument
  to a number in the routine, as in `101 - n` for `if n > 100`. Otherwise, give one in
  the proof: `leafel_measure fun a b => b.toNat`.
- `satisfies` lists laws: statements about the routine and others as functions, such
  as `∀ x : Int, decode (encode x) = x`. The parameters and `result` aren't in scope, and
  nor are the type parameters: a law declares its own, as in
  `fusion {A B C}: ∀ f : A → B, ∀ g : B → C, ...`. It holds for all types, and each call in
  it may be at different ones.
- A law sees the body of every routine it names, and only the contracts and laws of the
  routines those call. The theorem has the body as an equation. For a routine that calls
  itself, it is one equation for each form that a `match` on a parameter takes apart, as in
  `∀ n rest m, exec (Push n :: rest) m = exec rest ...`, so `simp [*]` can rewrite with them
  without going on forever.
- A law assumes a call's `requires` where that is about values the law quantifies over, so
  `∀ x : Int, half x ≤ x` needs no `x ≥ 0 →`. The rest must be proved: in
  `decode (encode x)`, that `decode` allows what `encode` returns, and in `half 3`, that
  `3 ≥ 0`. The theorem in `Theorems.lean` shows what is assumed. Quantifiers in contracts
  work the same way.
- `predicate` names a condition for use in contracts, laws, invariants and other predicates.
  It can't call routines, but its parameters may be functions. It can use itself on a part
  of a parameter that `match` takes apart, the same parameter each time, as in
  `predicate below (t : Bst) (k : Int) := match t with | Leaf => true | Node l v r => v < k ∧ below l k ∧ below r k`.
  It then can't have functions as parameters.
- Parameters of routines may be functions too, written `f : Int → Int → Bool`. The argument
  is the name of a routine, or any other function. All that is known about `f` is
  what `requires` says. `f` can't take functions itself, and a routine can't pass itself
  along.
- Functions are values like any other: in lists, as in `applyAll [half, double] x`, in
  fields, as in `record Order {T}` with `le : T → T → Bool`, and as results, as in
  `routine pick (b : Bool) : Int → Int := if b then double else triple`. A type parameter can
  stand for a function type. `Int → Int → Int` takes two arguments, and `Int → (Int → Int)`
  takes one and returns a function. A field that is a function is called as `o.le x y`; any
  other function value is called by naming it first, as in `let f := pick b` and then `f x`.
  Code can't compare functions, or values that hold them, since Lean can't; contracts can,
  as in `result = double`.
- `allows f x` says that `f` is defined at `x`: it returns a valid result. A routine is
  defined wherever its arguments are valid and meet its `requires`. A routine that takes `f`
  requires, without saying so, that `f` is defined at every valid argument, which is
  `allows f`. So `best le xs` requires it of `le`, which has no `requires`, so it is. To
  accept functions that aren't, a routine says where they must be defined: a routine that
  requires `∀ x ∈ xs, allows f x`, and applies `f` to each element of `xs`, can be given
  `half`, which requires `x ≥ 0`, with a list of numbers that are. Then each call to `f`
  must show `allows`, as a call to a routine shows its `requires`, and so must a call to any
  other function value. `ensures total: allows result` says that a function that a routine
  returns is defined everywhere, and `invariant total: allows le` the same of a field.
  `allows` can be used in contracts, laws, invariants and predicates, but not in code.
- In Lean a function is a value, `Leafel.Fn2 Int Int Bool`: its code. Theorems apply it as a
  function, `f x y`, which is what its code returns where it is defined, and write
  `allows f x y` as `f.allows x y`.
- Routines and predicates may have type parameters, declared as in `{T U}`. Calls don't
  mention them: the arguments settle what they stand for, which can be any type. A generic
  routine that is a value, as in `[same]`, gets them from the type that is expected there. The theorems are proved once, for every type that has a value (`Nonempty`
  in Lean), which every Leafel type does.
- Nothing is known about a `T`, except which of its values are valid, whatever that means:
  a `T` could be a record. Contracts can use `=` and `∈` on it, but code can't, except
  to compare a list with `[]`. If code needs more, such as an order or a test for equality,
  pass it a function and say in `requires` what that does.
- A generic routine can only call itself with the types it was given. Passed as an
  argument, as in `map same xs`, it gets its types from what is known of the others.
- A `record` lists its fields, as in `low high : Int`, and then may have an `invariant` of
  `name: condition` clauses about them. Records can contain other records and lists of
  them, but not themselves.
- `Range { low := 1, high := 2 }` makes a record, `r.low` is a field, and
  `{ r with low := 3 }` is a copy with some fields changed. Code can compare records
  with `=`.
- A record can have type parameters, as in `record Pair {A B}` with fields `first : A` and
  `second : B`. Its type is written `Pair Int Bool`, or `List (Pair Int T)`. Making one
  doesn't mention them: `Pair { first := 1, second := true }`, where the fields settle what
  they stand for, and a copy such as `{ p with first := "one" }` can change them. Each type
  parameter must appear in a field. As in a generic routine, the invariant can use `=` and
  `∈` on the fields whose types are type parameters, but code can't.
- Every record satisfies its invariant, and so does every record inside a value. Making
  one has to prove that, once for each clause, and everything else can count on it: what
  a routine is given, what its calls return, and the values that contracts, laws and
  predicates quantify over. So a theorem has `r.low ≤ r.high` among its premises for a
  parameter `r : Range`, and `∀ x ∈ rs, x.low ≤ x.high` for `rs : List Range`.
- A `Pair A B` is valid when its fields are, and when it satisfies its invariant. For
  `p : Pair Int Range`, that is `True ∧ p.second.low ≤ p.second.high`: the `True` is there
  for `first`, which can't be invalid, so that the statement has the same shape whatever
  `A` stands for.
- An invariant can use predicates, including ones about its own type, as `ordered: below l k ∧
  above r k` does in a sorted tree, `type Bst | Leaf | Node (l : Bst) (k : Int) (r : Bst)`.
  It can call routines too, but not one that takes its type: routines are proved for valid
  arguments, and what makes a value valid would then depend on the routine. The theorems
  know those routines by their contracts and laws, and a routine that uses the record relies
  on them being correct. A theorem that knows such a routine `atMost` also knows that it
  is what the code returns, `∀ a b : Int, atMost a b = Demo.atMost.Value a b`: that is what
  validity says, as `Leafel.valid`, wherever it isn't written out, as for a generic routine
  used at a record type.
- The calls in an invariant must be allowed, as in a contract. The record has theorems that
  say so, such as `Demo.Scores.calls_largest.nonempty`, which are about any fields that are
  valid and satisfy the invariant. Nothing else relies on them, so `leafel status` lists the
  record beside the routines, and `leafel verify` checks them on their own.
- A variant type lists its forms, each with its fields, and each may have an `invariant`
  about its own fields:
  ```
  type Shape
    | Circle (r : Int)
      invariant
        positive: r > 0
    | Rect (w h : Int)
    | Dot
  ```
  Forms start with a capital letter. `Circle 3` and `Dot` make values, and
  `match s with | Circle r => ... | Rect w h => ... | Dot => ...` takes them apart. Making one
  has to prove the invariant of its form, as `Demo.f.makes_Circle.positive`, and each case
  of a `match` knows it. A form without fields has no invariant. A variant type can have type
  parameters, as in `type Maybe {T}` with forms `Nothing` and `Just (value : T)`.
- A variant type can contain itself, as in `type Tree {T}` with the forms `Leaf` and
  `Node (left : Tree T) (value : T) (right : Tree T)`, or in a list, as in
  `type Rose {T} | Branch (value : T) (kids : List (Rose T))`. Only those two: not in other
  types, as `Option (Tree T)`, nor with other type arguments, as `Tree Int`. It needs a form
  that doesn't contain it directly. A routine that takes one apart and calls itself on the
  parts terminates because each part is smaller: `leafel prove` tries `sizeOf` as the measure,
  of the value or of a list of them. Since a routine can't call another that calls it back,
  one that goes through a `Rose` takes a list of them, as in
  `match ts with | [] => 0 | t :: rest => match t with | Branch v kids => v + total kids + total rest`.
- `Option T`, with the forms `None` and `Some (value : T)`, is built in. It is Lean's
  `Option`.
- Theorems say that a value of a variant type is valid with `Leafel.valid s`, and for each
  form there is a lemma such as `Shape.valid'Circle r : Leafel.valid (Shape.Circle r) = (r > 0)`,
  which `grind` uses.
- A type parameter can stand for a record, so theorems about a generic routine say which
  values are valid with `Leafel.valid x`, and a quantifier over a `T`, in a contract, law
  or predicate, counts only valid values. For `Int`, `Bool` and `String`, every value is
  valid.
- A routine that takes a record can be the argument of another, as in `best wider rs`
  for `wider (a b : Range) : Bool`: whatever calls it is given valid ranges. A law about
  it, such as `transitive wider`, is about valid ranges only.
- `predicate sorted (xs : List Int) from Lean` and `function gcdOf (a b : Int) : Int from Lean`
  declare a predicate and a function that `Bridge/Demo.lean` defines, in the namespace
  `Demo.Bridge`. Contracts, laws, invariants and predicates can use them, but code can't:
  `euclid` ensures `result = gcdOf a b`, where `gcdOf` is `Int.gcd`, and `first` requires
  `sorted xs`. `leafel gen` starts the file if it is missing, with `sorry` for each
  definition. `leafel status` says what the file is missing, and what in it uses `sorry`:
  nothing that mentions that is proved. The project's `lakefile.toml` needs a `Bridge`
  library, as in `examples/demo`.
- Leafel trusts the declared type, and Lean checks that the definition has it when it builds
  `Theorems.lean`. In Lean, each parameter that is a function is followed by its domain:
  the arguments that are valid and meet its `requires`. For `monotone half`, where `half`
  requires `x ≥ 0`, the theorem says `Bridge.monotone (⇑half) (fun (x'1 : Int) => x'1 ≥ 0)`,
  where `⇑half` is `half` as a function of Lean's, so
  the definition can say what holds where `half` is defined:
  `abbrev monotone (f : Int → Int) (dom : Int → Prop) : Prop := ∀ a b, dom a → dom b → a ≤ b → f a ≤ f b`.
  An `abbrev` lets `leafel_auto` see through the definition, and a `def` leaves that to you.
- A function from Lean can be a value in contracts, laws, invariants and predicates, as in
  `monotone twice` or `map twice xs`, unless it takes functions. In Lean it is
  `Leafel.Fn1.ofFun Bridge.twice`, which returns what `Bridge.twice` does. It is defined
  wherever its result is valid, so `allows f` holds for a function from Lean that returns an
  `Int`, and for one that returns a `Range` says that every range it returns satisfies the
  invariant. Something from Lean is given `Bridge.twice` itself, and its domain.
- `type Nat from Lean` declares a type that the same file defines, as in
  `abbrev Nat : Type := _root_.Nat`, and `type Bag {T} from Lean` one with a type
  parameter. Leafel knows nothing about it except what comes from Lean says, so `0` isn't a
  `Nat`: convert with a function from Lean. It must have a value (`Nonempty`). Contracts,
  laws, invariants, predicates and what comes from Lean can use it, as in `∀ n : Nat, ...`,
  but a routine's parameters and result and a record's fields can't, since code never has a
  value of it. The law of `size` is about every `n : Nat`.
- Every value of a type from Lean without type parameters is valid. One with them says
  which of its values are valid, with an instance of `Leafel.Valid`, and that all are when
  all values of its type parameters are, with one of `Leafel.AllValid`. In the demo, a
  `Bag Range` is valid when its ranges are, so the law of `span`, about every
  `b : Bag Range`, is about bags of valid ranges, as one about every `rs : List Range` would
  be. A `@[grind =]` lemma that says what validity means lets `leafel_auto` use it.
- Dividing requires a nonzero divisor. In contracts, `x / 0` is `0` and `x % 0` is `x`,
  as in Lean.
- Contracts may also use `∀ x ∈ xs, p` and `∀ x : Int, p` (and `∃`).
- Every symbol has an ASCII spelling: `<=`, `>=`, `!=`, `and`, `or`, `not`, `==>`, `in`,
  `forall`, `exists`.

Programs don't test their contracts, so one that isn't proved can return wrong answers.
It stops with a message only if it divides by zero or needs a case that a `match` omits.

`leafel eval` does test the contracts of the calls in the expression you give it, and the
invariants of the records it makes, though not of the calls that those make. It can't test contracts that quantify over a whole type,
call routines or functions, or use predicates or definitions from Lean, and it never tests laws.

## VSCode

`editors/vscode` shows what is proved as you work. To try it without installing it:

```
code --extensionDevelopmentPath=$PWD/editors/vscode examples/demo
```

To install it, run `npx @vscode/vsce package --allow-missing-repository --skip-license` in
`editors/vscode`, then `code --install-extension leafel-0.1.0.vsix`.

- Marks in the margin show whether each routine, record and clause is proved (✓), unproved (○) or
  has a proof that no longer works (✗). The Problems panel says why, and which path is to blame.
  Right-clicking a mark offers `Go to Leafel Proof`, which opens the proof of the theorem behind
  it, or asks which one when there are several, such as beside a routine.
- Hovering over a clause shows its Lean theorem, with a link to the proof. If there is no
  proof yet, the link begins one.
- Ctrl-clicking a routine or predicate, or `Go to Definition` (F12), goes to where it is
  declared. This works without checking, and in untrusted workspaces too.
- The line above each routine lists its theorems, and so does the line above a record that
  has any. The status bar counts verified routines and records.
- The command palette has `Leafel: Prove What Can Be Proved Automatically` and
  `Leafel: Verify Project`.

Saving a source file regenerates its Lean files; opening one changes nothing. The plugin
runs `lake exe leafel` (see the `leafel.command` setting), and only in trusted workspaces.
With the Lean extension, adding `"leafel"` to `lean4.input.languages` lets you type `\and`
for `∧`. `npm test` in `editors/vscode` tests the plugin in a VSCode without a window.

## What `leafel verify` establishes

1. The generated files are exactly what the source generates.
2. Lean accepts every proof, and together they prove `Correct` for every routine:
   if `requires` holds and the arguments are valid, the code in `Code.lean` returns a
   valid result satisfying `ensures`. For a generic routine that holds whatever valid
   means for each type parameter, as `Leafel.Valid`. For a routine that takes functions,
   it holds for every valid function it is given: the code of one that returns a valid
   result for valid arguments. For every routine with laws they also prove `Lawful`: what the code computes satisfies
   them. In these statements `Demo.le.Value` is what `Demo.le` returns, as a function.
   Every call in an invariant is allowed, whatever the fields are, as long as they are valid
   and satisfy the invariant.
3. No proof uses `sorry` or any axiom beyond Lean's standard three.
4. `leanchecker` accepts each compiled file.

You still trust the translator to say in Lean what the source says, Lean's kernel, and
Lean's compiler. `Correct` is about mathematics, so it doesn't rule out running out of
memory or stack. You also have to read the contracts, and the definitions from Lean that
they use: proofs show that the code meets them, not that they say what was intended.

Lean files can run arbitrary code when they are built, so verify a stranger's project in
a sandbox. `verify` isn't hardened against proof files written to deceive it.

## Not supported yet

Type inference for parameters, loops, mutable state, input and output, mutual recursion,
functions that take functions, partial application, anonymous functions, records that contain
themselves, variant types that contain themselves inside types other than `List`, and imports
between source files.

## This repository

| Path | Contents |
| --- | --- |
| `Translator/` | Parser, type checker and generator |
| `Main.lean` | The `leafel` command |
| `Leafel/` | Library used by projects: run time, soundness lemmas, proof automation |
| `editors/vscode/` | The VSCode plugin |
| `Tests.lean`, `tests/` | `lake test` |
