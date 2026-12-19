# Working on Leafel

The README describes the language and the `leafel` command. This file is about the
translator's insides.

## Commands

- `lake build` builds the tool (`.lake/build/bin/leafel`) and the `Leafel` library.
- `lake test` runs `Tests.lean`: rejected programs, `eval` results, and `status`/`verify`
  on copies of `tests/project`, `examples/demo` and `examples/calc`. It takes several minutes.
  It runs `.lake/build/bin/leafel` but doesn't rebuild it: run `lake build` first.
- `cd editors/vscode && npm test` tests the plugin.

`examples/demo/Generated/` and `examples/calc/Generated/` are committed, and `lake test`
fails if they aren't what the source generates. After changing the generator, run
`../../.lake/build/bin/leafel gen` in each and commit the result. `tests/project/Generated/`
is not committed.

`examples/calc` is a compiler from expressions to a stack machine, whose laws are proved
by induction. `lake test` checks that `leafel prove` proves all of it with an empty proofs
file, so a change to the automation in `Leafel/Prove.lean` that loses one fails there.

`Tests.lean` matches the text that `leafel status` prints.

`tests/project/src/` has one module per topic: `Basics`, `Laws`, `Functions`, `Matches`,
`Generics`, `Records`, `Bridged`, `Variants` and `Order`. `Bridged` uses definitions from Lean, in
`tests/project/Bridge/Bridged.lean`, which is committed. Modules can't import each other,
so one that needs a routine from another has a copy at the top. Every routine, record and variant type there must verify, unless one of the
comment lines just above it starts with `-- ✗` (wrong on purpose, or not automatic); the test
checks both ways. So a new test is a new routine, with `-- ✗` if it shouldn't verify. A test
that names a position, as in `at 139:30`, has to change when lines above it move: add new
routines at the end of a module.

## Pipeline

1. `Translator/Syntax.lean`: tokens, the parser and the source AST (`Expr`, `Decl`). `Ty.fn`
   takes all its parameters at once, so `Int → (Int → Int)`, which returns a function, is
   not `Int → Int → Int`. A call is by name (`Expr.call`), or to a field (`Expr.apply`).
2. `Translator/Checked.lean`: the checked program. `Pure` is a checked expression, and
   `Core` is a routine's body, where each step that can fail (a call, `/`, `%`) is a step
   of its own. A `match` (`Pure.cases`, `Core.cases`) has a `Case` for each form of its value,
   in the order of `Ty.ctors` (for a list, `nil` and `cons`); one the source leaves out is
   `Core.omitted`, and `_` (an `Arm` of the source) is lowered once for each form it covers.
   A case's `Pattern` can take parts apart too; `compileMatch` (in `Check`) turns the cases
   into a `match` on one value at a time, a part at a time, binding the names in the
   patterns in the environment, so the checked program only ever has one-level `match`es.
   `Ty.pattern`, `Ty.leanPattern` and `Ty.ctorValue` write a form as Leafel and Lean
   patterns and as a value. A variant type (`type Shape | Circle (r : Int) ...`) is a
   `CheckedRecord` with `ctors` (`CheckedCtor`, each with its fields and invariant) and no
   fields of its own, and its type is `Ty.record`; `rd.forms` treats a record as a type with
   one form. `Pure.make` and `Core.make` carry the form (`ctor`). A `match` from a contract,
   law or predicate is `named` (the last argument of `Pure.cases`), and is printed with the
   type's `cases'` (`Pure.named`), not as a Lean `match`, for the same reason as validity
   below; calls in its cases assume what form the value has (`guardValue`). `Option` is the built-in
   `optionRecord`, which is Lean's `Option` (`leanCtor`) and isn't generated.
   Contracts and laws are `Spec`s, and their `Duty`s are the calls in them
   that must be allowed. `Pure.bridged` is a use of a predicate or function from Lean
   (`predicate ... from Lean`, `function ... from Lean`); each function among its arguments is
   followed by its domain, a `Pure.lam`, which `checkApp` (in `Check`) builds from the
   function's validity and `requires`. `Pure.leanFn` is a function from Lean as a value
   (`Leafel.Fn1.ofFun Bridge.f`); `Pure.applied` and `Pure.allowing` turn a call to one, or
   `allows` of one, into a use of the definition and the validity of its result, and
   `Pure.subst` uses them. `Ty.bridged` is a type from Lean (`type ... from
   Lean`), which code never has a value of (`checkRuns` in `Check`). Its values are all
   valid if it has no type parameters; otherwise `Bridge/<Module>.lean` says which are, with
   instances of `Leafel.Valid` and `Leafel.AllValid`.
3. `Translator/Validity.lean`: what it takes for a value to be valid (every record in it
   satisfies its invariant), and writing that out once types are known. A value of a variant
   type is the exception: its validity stays `Leafel.valid x`, because Lean can't tell that
   `match`es made at different types agree. Its instance has the `match`
   (`CheckedRecord.formValidity`), and a `rfl` lemma for each form, `Shape.valid'Circle`,
   is what the proofs use (`Eq.mp`/`Eq.mpr`, in `Soundness`). A variant type that contains
   itself (`recursive`), directly or in a list, has the recursive definition `Tree.valid'`
   behind its instance, and `Ty.validity` leaves the type itself out while it looks at the
   forms, so it ends. Where that makes every value valid, `Leafel.AllValid` says so, by the
   recursive theorem `Tree.valid'all`. Lean doesn't derive `DecidableEq` for a type that
   contains itself in a list, so `nestedDecEq` (in `Code`) writes it out.
4. `Translator/Guard.lean`: which `requires` of the calls in a contract or law it may assume,
   and which it must show (the `Duty`s).
5. `Translator/Order.lean`: declarations may come in any order. `orderDecls` puts them in one
   where each comes after what it relies on, keeping the source order where it can (so the
   output doesn't change for a file already in order), or reports the circle. A record or
   variant type is two `Step`s: its fields or forms, then its invariants, which routines and
   quantifiers over it need; a predicate that only takes it apart needs only the first, so an
   invariant can use a predicate about its own type. The parser learns the type names first
   (`declaredTypes`).
6. `Translator/Check.lean`: type checking, and lowering source to `Core`. `checkFile` checks the
   steps in order, a record or variant type first without its invariants (`invariantAfter`
   says where they go in the output). A predicate that uses itself (`recursive`) does so on a
   part that `match` takes apart, and is a Lean `def` by structural recursion, never written out.
7. `Translator/Generate.lean`: `Code.lean`, `Theorems.lean` and `Soundness.lean` from a
   `CheckedFile`, and the list of `Obligation`s that `leafel status` reports on. The parts
   are in `Translator/Generate/`, each importing the one before:
   - `Print`: expressions and types as Lean text.
   - `Code`: the program, and the program `leafel eval` runs.
   - `Obligation`: what has to be proved, and `Known`, what is known at a point in a
     routine, which becomes a theorem's premises.
   - `ValidityProofs`: proofs that values are valid.
   - `Functions`: `Subject`, a routine that a theorem treats as a function, and what the
     theorem knows about it; and routines that take functions. A function that is a value is
     `Leafel.Fn1`, `Leafel.Fn2`, ... (in `Leafel/Runtime.lean`): its code, the same object in
     code and theorems, where `f x` is what the code returns. A routine that is a value
     somewhere in the module (`Gen.valued`) is one in every theorem that knows it.
     A theorem knows the body of a routine that a law names as equations (`Equation`): one,
     unless the routine calls itself, and then one for each form that a `match` on a
     parameter takes apart (`Core.equations`), each proved from `b'f` at that form.
   - `Soundness`: `walk`, which goes down each path of a body collecting obligations and
     writing the soundness proof; the statements of correctness; laws.
   - `Records`: the theorems that belong to a record, and its `Leafel.Valid` instance.

   Generator functions take `gen : Gen` (in `Print`): the module's name, records,
   routines and predicates. `gen.record r` and `gen.routine f` look one up, and panic if there is none,
   since the checker has made sure there is. Helpers for writing text (`indent`, `applied`,
   `lines`, `conj`, `tuple`, ...) are in `Leafel.Text`, which only the generator opens.
8. `Main.lean`: the commands. It writes temporary Lean files under `.lake/leafel/` to
   find out what is proved (`#leafel_report`, in `Leafel/Report.lean`), and what
   `Bridge/<Module>.lean` is missing or leaves as `sorry` (`#leafel_bridge`).

The generated output depends only on the source text, never on positions. A refactor
of the translator should leave the output for `examples/demo`, `examples/calc` and `tests/project`
unchanged, byte for byte, so compare them before and after.

## Adding to the language

A new kind of `Pure` expression goes in `Pure.children` and `Pure.mapChildren`, which most
traversals rely on. Those that match every case are `Pure.ty`, `Pure.term` and `Pure.prop`
(in `Generate/Print`), `guardValue` (in `Guard`), and `Pure.instTypes` if it holds a type.

A new kind of `Core` step goes in `Core.next`, which `Core.steps` and the traversals that
collect something from every step rely on. `lower` and `lowerTail` (in `Check`) make the
steps, and those that match every case are `Core.resultTy` (in `Check`), `Core.code`,
`Core.value`, `Core.yields` and `walk`.

## Names in generated proofs

Leafel identifiers can't contain `'`, so names with `'` never clash with source names.
`Soundness.lean` uses these:

| Name | Is |
| --- | --- |
| `allows'f` | the `requires` clause, not written in the source, that the function parameter `f` is defined at every valid argument, as in `calls_best.allows'f`; there is none if a clause says `allows` of `f` |
| `o'<clause>` | the hypothesis for the theorem of one obligation, e.g. `o'calls_half'x_nonneg` |
| `o'<clause>'i` | path `i` of it, split off with `have ⟨...⟩ := o'...` |
| `c'f` | hypothesis that `f` is correct (`f.Correct`) |
| `l'f` | hypothesis that `f` satisfies its laws (`f.Lawful`); `l'f'i'j` is path `j` of law `i` |
| `e'f` | that the code of `f` returns `f.Value` and meets its contract |
| `b'f` | that `f.Value` equals what the body of `f` says; the theorem's equations for each form come from it |
| `y'f` | that the code of `f` yields the body's value (`Leafel.Yields`) |
| `v'f` | that `f`, as a value, is defined wherever its arguments are valid and meet its `requires` |
| `h'n` | a fact on the current path: a condition, an equation, a validity; in `T.decEq'`, that field `n` is equal |
| `v'n` | that the `n`th parameter that can be invalid is valid; `v'` is also the bound variable of validity lambdas |
| `x'n` (in `Theorems.lean`) | argument `n` of a domain, the `fun` that says where a function given to a definition from Lean is defined |
| `q'i` | part `i` of what `f` ensures |
| `measure'`, `main'`, `k'`, `ih'`, `k'lt` | the induction for a recursive routine |
| `R.valid'def` (in `Theorems.lean`) | what it takes for a value of the record `R` to be valid, for `grind` |
| `T.valid'F` (in `Theorems.lean`) | what it takes for the form `F` of the variant type `T` to be valid |
| `T.cases'`, `List.cases'`, `Option.cases'` | a `match` in a contract, law or predicate, with an argument for each form |
| `T.valid'all`, `T.sizeOf'pos`, `T.decEq'`, `T.decEq'List` | that every value of a variant type that contains itself is valid where those of its type parameters are; that each has a positive size; its test for equality, where Lean doesn't derive one |
| `T.valid'`, `T.repr'` | what it takes for a value of a variant type that contains itself to be valid, and how a value of a variant type prints |
| `dom'f` (in `Theorems.lean`) | the domain of `f`, in the check that a definition from Lean has its declared type |
| `a'n` (in `Theorems.lean`) | argument `n` of a function in `allows f`, which says that `f` is defined at every valid argument |

Theorems refer to a predicate `p` as `Predicate.p`, and to a definition from Lean as
`Bridge.p`, because a law's theorem may have the same name.

Generated variables that are not proofs get `_2`, `_3`, ... (`fresh` in `Check.lean`).

## Design preferences

When a choice trades complexity in the generated Lean against restrictions in the
Leafel language, keep the language clean and flexible.
