import Translator.Check
import Translator.Generate

/-! Run with `lake test`. The first part checks the translator's error messages.
The rest runs the `leafel` command on the example and on `tests/project`, in
scratch copies. -/

open Leafel

/-- A record with an invariant, for the tests below that need one. -/
def rangeRecord : String := "record R\n  lo hi : Int\n  invariant\n    ok: lo ≤ hi\n"

/-- A record with a type parameter. -/
def boxRecord : String := "record Box {A}\n  x y : A\n"

/-- Source text, and the error it must produce. -/
def rejected : List (String × String) := [
  ("routine f (x : Int) : Int := x + \"a\"", "1:34: expected type Int, but this has type String"),
  ("routine f (x : Int) : Bool := x", "1:31: expected type Bool, but this has type Int"),
  ("routine f (x : Int) : Int := if x then 1 else 2", "1:33: expected type Bool, but this has type Int"),
  ("routine f (x : Int) : Int := y", "1:30: unknown name `y`"),
  ("routine f (x : Int) : Int := g x", "1:30: unknown routine `g`"),
  ("routine f (x y : Int) : Int := f x", "1:32: `f` takes 2 argument(s), but is given 1"),
  ("routine f (x : Int) : Int requires a: f x > 0 := x", "1:39: a contract can't call its own routine, `f`"),
  ("routine f (x : Int) : Int := assert a: f x > 0; x", "1:40: a contract can't call its own routine, `f`"),
  -- Declarations in any order.
  ("routine f (t : Tree) : Int := g 1\nroutine g (x : Int) : Int := x\ntype Tree\n  | Leaf", "accepted"),
  ("routine f (x : Int) : Int := g x\nroutine g (x : Int) : Int := f x",
    "1:1: `f` uses `g`, which uses `f`: routines can't call each other in a circle, though one can call itself"),
  ("routine f (x : Int) : Int ensures a: g result = 1 := x\nroutine g (x : Int) : Int ensures b: f result = 1 := x",
    "1:1: `f` uses `g`, which uses `f`: routines can't call each other in a circle, though one can call itself"),
  ("type Bst\n  | Leaf\n  | Node (l : Bst) (k : Int) (r : Bst)\n    invariant\n      small: size l ≥ 0\nroutine size (t : Bst) : Int := 0", "1:1: the invariant of `Bst` uses `size`, which uses the invariant of `Bst`: a routine is proved for valid arguments, so an invariant can't call one that takes its type, but it can use a predicate"),
  ("predicate p (x : Int) := q x\npredicate q (x : Int) := p x",
    "1:1: `p` uses `q`, which uses `p`: predicates can't use each other in a circle, though one can use itself"),
  ("predicate p (xs : List Int) := match xs with | [] => true | x :: rest => p xs",
    "1:1: `p` uses itself, so each use must be on a part of the same parameter, taken apart by `match`, as `below l k` is in `match t with | Node l v r => below l k`"),
  ("predicate p (xs ys : List Int) := match xs with | [] => true | x :: rest => match ys with | [] => true | y :: more => p rest ys ∧ p xs more",
    "1:1: `p` uses itself, so each use must be on a part of the same parameter, taken apart by `match`, as `below l k` is in `match t with | Node l v r => below l k`"),
  ("predicate p (f : Int → Bool) (xs : List Int) := match xs with | [] => true | x :: rest => p f rest",
    "1:1: `p` uses itself, so it can't have functions as parameters"),
  ("routine g (x : Int) : Int := x\nroutine f (x : Int) : Bool := ∀ y ∈ [x], g y = y", "2:42: a quantifier can't call routines such as `g`, except in a contract"),
  ("routine f (x : Int) : Int requires a: result > 0 := x", "1:39: `result` can only be used in `ensures`"),
  ("routine f (x : Int) : Int requires a: x := x", "1:39: expected type Bool, but this has type Int"),
  ("routine f (x : Int) : Bool := 0 < x < 5", "1:37: comparisons can't be chained: join them with `∧`"),
  ("routine f (x : Int) : Bool := ∀ y : Int, y = x", "1:31: a quantifier over a whole type can only be used in a contract"),
  ("routine f (x : Int) : Int requires x > 0 := x", "1:36: this needs a name, as in `positive: x > 0`"),
  ("routine f (x : Int) : Int\n  requires\n    a: x > 0\n    x > 1\n  := x", "4:5: this needs a name, as in `positive: x > 0`"),
  ("routine f (x : Int) : Int := assert x > 0; x", "1:37: this needs a name, as in `positive: x > 0`"),
  ("routine f (x : Int) : Int requires a: x > 0; a: x > 1 := x", "1:46: there is already a clause named `a`"),
  ("routine f (x : Int) : Int ensures a: x = x := assert a: x = x; x", "1:54: there is already a clause named `a`"),
  ("routine f (x : Int) : Int ensures eq_1: x = x := x", "1:35: `eq_1` is reserved: choose another name"),
  -- The theorem that a routine terminates is named `terminates`, and its measure `measure`.
  ("routine f (x : Int) : Int ensures terminates: x = x := x", "1:35: `terminates` is reserved: choose another name"),
  ("routine f (measure : Int) : Int := 1", "1:12: `measure` is reserved: choose another name"),
  ("routine f (x : Int) : Int requires a: x > 0 requires b: x > 1 := x", "1:45: expected `requires`, `ensures`, `satisfies` (in that order, and once each) or `:=`, found `requires`"),
  ("routine f (x : Int) : Int satisfies a: f x = x := x", "1:42: unknown name `x` (a law can't use the parameters, but it can begin with `∀ x : ...`)"),
  ("routine f (x : Int) : Int satisfies a: ∀ y : Int, f y := x", "1:51: expected type Bool, but this has type Int"),
  ("routine f (x : Int) : Int ensures a: x = x satisfies a: f 1 = 1 := x", "1:54: there is already a clause named `a`"),
  ("routine f (x : Int) : Int satisfies a: g 1 = 1 := x", "1:40: unknown routine or predicate `g`"),
  ("routine f (x : Int) : Int satisfies a: f + 1 = 2 := x", "1:40: expected type Int, but this has type Int → Int"),
  ("routine f (x : Bool) : Bool satisfies a: f (∀ y : Int, y = y) := x", "1:45: a condition that can't be tested can't be an argument"),
  ("predicate p (f : Int → Bool) := ∀ x : Int, f x\nroutine f (x : Int) : Int satisfies a: p f := x", "2:42: expected type Int → Bool, but this has type Int → Int"),
  ("predicate p (f : Int → Bool) := ∀ x : Int, f x\nroutine f (x : Int) : Bool satisfies a: p 3 := true", "2:43: expected type Int → Bool, but this has type Int"),
  ("predicate p (f : Int → Bool) := ∀ x : Int, f x\nroutine f (x : Int) : Bool satisfies a: p f f := true", "2:41: `p` takes 1 argument(s), but is given 2"),
  ("predicate p (f : Int → Bool) := ∀ x : Int, f x\nroutine f (x : Int) : Bool ensures a: p f := true", "2:41: `f` can't be a value in its own body or contract"),
  ("predicate p (f : Int → Bool) := ∀ x : Int, f x\nroutine f (x : Int) : Bool := p f", "2:31: `p` is a predicate, so it can't be used in code"),
  ("predicate p (f : Int → Bool) := ∀ x : Int, f x\nroutine p (x : Int) : Int := x", "2:1: `p` is already defined"),
  ("routine g (x : Int) : Int := x\npredicate p (x : Int) := g x = x", "2:26: predicates can't call routines such as `g`, but they can have functions as parameters"),
  ("routine f (g h : Int → Int) : Bool := g = h", "1:41: code can't compare values of type Int → Int, since functions can't be compared"),
  ("predicate p (x : Int) := x", "1:26: expected type Bool, but this has type Int"),
  ("predicate p (x : Int) := p x", "1:1: `p` uses itself, so each use must be on a part of the same parameter, taken apart by `match`, as `below l k` is in `match t with | Node l v r => below l k`"),
  ("routine f (g : Int → Int) : Int := g", "1:36: expected type Int, but this has type Int → Int"),
  ("routine f (g : Int → Int) : Int := g 1 2", "1:36: `g` takes 1 argument(s), but is given 2"),
  ("routine f (g : Int → Int) : Int := g true", "1:38: expected type Int, but this has type Bool"),
  ("routine f (g : Int → Int) : Bool := ∀ x ∈ [1], g x = x", "1:48: a quantifier can't call functions such as `g`, except in a contract"),
  ("routine f (x : Int) : List (Int → Int) → Int := 1", "1:23: a function can't take functions as arguments, as `List (Int → Int) → Int` would"),
  ("record R\n  f : Int → Int\nroutine g (r : R) (x : Int) : Int := r.x 1", "3:40: `R` has no field `x`"),
  ("record R\n  n : Int\nroutine g (r : R) (x : Int) : Int := r.n 1", "3:40: this has type Int, which isn't a function"),
  ("record R\n  f : Int → Int\nroutine g (r s : R) : Bool := r = s", "3:33: code can't compare values of type R, since functions can't be compared"),
  ("routine f {T} (x : T) : T := x\nroutine g (x : Int) : Int := length [f]", "2:38: can't tell which types `f` is used with here"),
  ("predicate p (f : List (Int → Int)) from Lean", "1:14: something from Lean can take a function, but not `List (Int → Int)`"),
  ("routine f (g : (Int → Int) → Int) : Int := 1", "1:12: a function can't take functions as arguments, as `(Int → Int) → Int` would"),
  ("routine f (g : Int → Int) : Bool := allows g 1", "1:37: `allows` can only be used in contracts, laws, invariants and predicates"),
  ("routine f (g : Int → Int) : Int ensures a: allows 3 := 1", "1:51: expected the name of a function"),
  ("routine f (g : Int → Int) : Int ensures a: allows := 1", "1:44: `allows` needs a function, as in `allows f` or `allows f x`"),
  ("routine f (x : Int) : Int ensures a: allows x := 1", "1:45: `x` isn't a function"),
  ("routine f (allows : Int) : Int := 1", "1:12: `allows` is reserved: choose another name"),
  ("routine g {T} (x : T) : T := x\nroutine f (x : Int) : Int ensures a: allows g := 1", "2:45: can't tell which types `g` is used with here: give it arguments"),
  ("routine g (x : Int) : Int requires a: x > 0 := x\nroutine h (f : Int → Int) : Int := f 1\nroutine f (x : Int) : Int := h f", "3:32: `f` can't be a value in its own body or contract"),
  ("routine g (x : Int) : Int requires a: x > 0 := x\nroutine h (f : Int → Int) : Int := f 1\nroutine f (x : Int) : Int := h 3", "3:32: expected type Int → Int, but this has type Int"),
  ("routine g (x : Int) : Int requires a: x > 0 := x\nroutine h (f : Int → Int) : Int := f 1\nroutine f (x : Int) : Int := h h", "3:32: expected type Int → Int, but this has type (Int → Int) → Int"),
  ("routine f (xs : List Int) : Int := match xs with", "1:49: expected a case, such as `| [] => ...`, found the end of the file"),
  ("routine f (xs : List Int) : Int := match xs with | 0 => 1", "1:52: expected `[]`, a form such as `Circle r`, or a name for the first element, found `0`"),
  ("routine f (xs : List Int) : Int := match xs with | [] => 1 | [] => 2", "1:60: there is already a case for `[]`"),
  ("routine f (xs : List Int) : Int := match xs with | [] => match xs with | x :: _ => 1 | x :: _ => 2 | x :: _ => 3", "1:100: there is already a case for `x :: rest`"),
  ("routine f (xs : List Int) : Int := match xs with\n  | [] => 1\n  | [] => 2", "3:3: there is already a case for `[]`"),
  ("routine f (xs : List Int) : Int := match xs with\n  | [] => 1\n | x :: _ => 2", "3:2: this case doesn't line up with the others of its `match`"),
  ("routine f (xs : List Int) : Int := match xs with\n  | [] => match xs with\n  | [] => 2\n  | x :: _ => 3", "3:3: this lines up with the cases of another `match`: indent it differently"),
  ("routine f (xs : List Int) : Int := match xs with | x :: _ => true", "1:62: expected type Int, but this has type Bool"),
  ("routine f (xs : List Int) : Int := match xs with | [] => 1 | x :: _ => true", "1:72: expected type Int, but this has type Bool"),
  ("routine f (x : T) : Int := 1", "1:16: unknown type `T` (a type parameter must be declared, as in `routine f {T} ...`)"),
  ("routine f {T} (x : T) : Int := 1\nroutine g (x : T) : Int := 1", "2:16: unknown type `T` (a type parameter must be declared, as in `routine f {T} ...`)"),
  ("routine f {t} (x : Int) : Int := 1", "1:12: `t` must start with a capital letter, because it is a type"),
  ("routine f {T T} (x : T) : Int := 1", "1:14: `T` is already a type parameter"),
  ("routine f {Nat} (x : Nat) : Int := 1", "1:12: `Nat` is reserved: choose another name"),
  ("routine f {Test} (x : Test) : Int := 1", "1:12: `Test` is reserved: choose another name"),
  ("routine f {T} (x : Int) : List T := []", "1:12: `f` needs a parameter whose type mentions `T`"),
  ("routine f {T} (x : T) : T := 1", "1:30: expected type T, but this has type Int"),
  ("routine f {T U} (x : T) (y : U) : T := y", "1:40: expected type T, but this has type U"),
  ("routine f {T} (x y : T) : Bool := x = y", "1:37: code can't compare values of type T, unless it is given a function such as `eq : T → T → Bool`"),
  ("routine f {T} (x : T) (xs : List T) : Bool := x ∈ xs", "1:49: code can't compare values of type T, unless it is given a function such as `eq : T → T → Bool`"),
  ("routine f {T} (xs : List T) : Bool := xs = xs", "1:42: code can't compare values of type T, unless it is given a function such as `eq : T → T → Bool`"),
  ("routine f {T} (xs : List T) : Bool := ∀ x ∈ xs, x = x", "1:51: code can't compare values of type T, unless it is given a function such as `eq : T → T → Bool`"),
  ("routine f {T} (x : T) : Bool := x < x", "1:33: expected type Int, but this has type T"),
  ("routine f {T} (x : T) : T := x ++ x", "1:32: `++` joins strings or lists, not T"),
  ("routine f {T} (x : T) : Int ensures a: (if x = x then 1 else 2) = 1 := 1", "1:46: a condition that can't be tested can't be what `if` tests"),
  ("routine f (x : Int) : Int ensures a: (if x = x then (∀ y : Int, y = y) else true) := 1", "1:54: a condition that can't be tested can't be a branch of `if`"),
  ("routine f (x : Int) : Int ensures a: [∀ y : Int, y = y] = [] := 1", "1:39: a condition that can't be tested can't be in a list"),
  ("routine f {T} (x y : T) : T := x\nroutine g (x : Int) : Int := f x true", "2:34: expected type Int, but this has type Bool"),
  ("routine f {T} (x : List T) : Int := 1\nroutine g (x : Int) : Int := f []", "2:32: can't tell what type of list `[]` is here"),
  ("routine f {T} (x : List T) : Int := 1\nroutine g (x : Int) : Int := f x", "2:32: expected type List T, but this has type Int"),
  ("routine f {T} (x : T) : T := x\nroutine g (x : Int) : Int := f g", "2:32: `g` can't be a value in its own body or contract"),
  ("routine f {T U} (h : T → U) (x : T) : Int := 1\nroutine g (x y : Int) : Int := x\nroutine i (x : Int) : Int := f g x", "3:32: expected type T → U, but this has type Int → Int → Int"),
  ("routine f {T} (x : T) (n : Int) : Int := if n = 0 then 0 else f [x] (n - 1)", "1:65: expected type T, but this has type List T"),
  ("routine f {T} (x : T) : T := x\nroutine g (x : Int) : Int ensures a: f x = true := x", "2:44: expected type Int, but this has type Bool"),
  ("routine f {T} (x : T) : T satisfies a: ∀ x : T, f x = x := x", "1:46: unknown type `T` (a type parameter must be declared, as in `routine f {T} ...`)"),
  ("routine f {T} (x : T) : T ensures a {U}: true := x", "1:37: only a law can have type parameters"),
  ("routine f {T} (x : T) : T satisfies a {u}: true := x", "1:40: `u` must start with a capital letter, because it is a type"),
  ("routine f {T} (x : T) : T satisfies a {U U}: true := x", "1:42: `U` is already a type parameter"),
  ("routine f {T} (x : T) : T := x\nroutine g (h : Int → Bool) : Int := 1\nroutine i (x : Int) : Int := g f", "3:32: expected type Int → Bool, but this has type T → T"),
  ("routine f {T} (x : T) : T := x\nroutine g {A B} (h : A → B) (x : Int) : Int := 1\nroutine i (x : Int) : Int := g f x", "3:32: can't tell which types `f` is used with here"),
  ("routine f {T} (x : T) : T := x\nroutine g {A B} (h : A → B) (xs : List A) : List B := []\nroutine i (x : Int) : List Int := g f [g]", "3:40: can't tell which types `g` is used with here"),
  ("routine f (at : Int) : Int := 1", "1:12: `at` is reserved: choose another name"),
  ("routine f (x : Int) : Int := (x", "1:32: expected `)`, found the end of the file"),
  ("record A\n  x : A", "2:3: `A` can't contain itself"),
  ("record a\n  x : Int", "1:1: `a` must start with a capital letter, because it is a type"),
  ("record A\n  mk : Int", "2:3: `mk` is reserved: choose another name"),
  ("record A\n  x : Int\n  x : Bool", "3:3: `x` is already a field"),
  ("record A\n  x : Int\nrecord A\n  y : Int", "3:1: `A` is already defined"),
  ("record Option\n  x : Int", "1:1: `Option` is reserved: choose another name"),
  ("record A\n  x : Int\n  invariant\n    ok: y > 0", "4:9: unknown name `y`"),
  ("record A\n  x : Int\n  invariant\n    ok: x", "4:9: expected type Bool, but this has type Int"),
  (rangeRecord ++ "routine f (x : Int) : R := R { lo := x }", "5:28: `R` needs a value for its field `hi`"),
  (rangeRecord ++ "routine f (x : Int) : R := R { lo := x, hi := x, mid := x }", "5:50: `R` has no field `mid`"),
  (rangeRecord ++ "routine f (x : Int) : R := R { lo := x, lo := x, hi := x }", "5:41: `lo` is already given"),
  (rangeRecord ++ "routine f (x : Int) : R := R { lo := x, hi := true }", "5:47: expected type Int, but this has type Bool"),
  (rangeRecord ++ "routine f (x : Int) : Int := x.lo", "5:32: `lo` is a field, but this has type Int, which isn't a record"),
  (rangeRecord ++ "routine f (r : R) : Int := r.mid", "5:30: `R` has no field `mid`"),
  (rangeRecord ++ "routine f (x : Int) : Int := { x with lo := 1 }", "5:32: expected a record, but this has type Int"),
  (rangeRecord ++ "routine f (r : R) : R := r ++ r", "5:28: `++` joins strings or lists, not R"),
  (rangeRecord ++ "routine f {R} (x : R) : Int := 1", "5:12: `R` is a record: choose another name"),
  ("record P {A}\n  x : Int", "1:11: `P` needs a field whose type mentions `A`"),
  ("record P {P}\n  x : P", "1:11: `P` is the name of the record: choose another name"),
  ("record A {T}\n  x : List (A T)", "2:3: `A` can't contain itself"),
  (boxRecord ++ "routine f (p : Box) : Int := 1", "3:19: expected a type: `Box` takes 1 type, as in `Box Int`, found `)`"),
  (boxRecord ++ "routine f {T} (p q : Box T) : Bool := p = q",
    "3:41: code can't compare values of type Box T, unless it is given a function such as `eq : Box T → Box T → Bool`"),
  (boxRecord ++ "routine f (x : Int) : Int := let b := Box { x := [], y := [] }\n  1", "3:50: can't tell what type of list `[]` is here"),
  (boxRecord ++ "routine f (x : Int) : Box Bool := Box { x := true, y := x }", "3:57: expected type Bool, but this has type Int"),
  (boxRecord ++ "routine f (b : Box Int) : Int := let c := { b with x := true }\n  1", "3:57: expected type Int, but this has type Bool"),
  (boxRecord ++ "routine f (b : Box Int) : Box Bool := { b with x := true }", "3:39: the field `y` of the copy would have type Bool, but it has type Int"),
  (boxRecord ++ "routine f (b : Box Int) : Int satisfies l {B}: ∀ b : Box B, f b = 1 := 1", "3:63: expected type Box Int, but this has type Box B"),
  ("function f (x : Int) : Int from Lean\nroutine g (x : Int) : Int := f x", "2:30: `f` comes from Lean, so it can only be used in contracts, laws and invariants"),
  ("function f (x : Int) : Int from Lean\nroutine g (x : Int) : Bool := ∀ y ∈ [x], f y = y", "2:42: `f` comes from Lean, so it can only be used in contracts, laws and invariants"),
  ("function f (x : Int) : Int from Lean\nroutine g (x : Int) : Int ensures a: f = 1 := x", "2:42: expected type Int → Int, but this has type Int"),
  ("predicate p (x : Int) from Lean\nroutine g (x : Int) : Int ensures a: p = true := x", "2:38: `p` is a predicate and needs arguments"),
  ("function f (x : Int) : Int from Lean\nroutine h (k : Int → Int) (x : Int) : Int := k x\nroutine g (x : Int) : Int := h f x",
    "3:32: `f` comes from Lean, so it can only be used in contracts, laws and invariants"),
  ("function f (x : Int) : Int from Lean\nroutine g (x : Int) : Int → Int := f", "2:36: `f` comes from Lean, so it can only be used in contracts, laws and invariants"),
  ("function f (k : Int → Int) (x : Int) : Int from Lean\npredicate p (k : Int → Int → Int) := true\nroutine g (x : Int) : Int ensures a: p f := x",
    "3:40: `f` takes functions, so it can't be a value"),
  ("function f {T} (x : T) : Int from Lean\nroutine g (x : Int) : Int ensures a: allows f := x", "2:45: can't tell which types `f` is used with here: give it arguments"),
  ("function f {T} (x : T) : Int from Lean\nroutine g (x : Int) : Int ensures a: f = f := x", "2:38: can't tell which types `f` is used with here"),
  ("function f (x : Int) : Int from Lean\nroutine g (x : Int) : Int ensures a: f true = 1 := x", "2:40: expected type Int, but this has type Bool"),
  ("function f (x : Int) : Int from Lean\npredicate f (x : Int) := true", "2:1: `f` is already defined"),
  ("function f (x : Int) : Int := x", "1:28: expected `from Lean` (a function is defined in Lean), found `:=`"),
  ("predicate p (x : Int) from Python", "1:28: expected `Lean`, found `Python`"),
  ("predicate p (x : Int) = true", "1:23: expected `:=` or `from Lean`, found `=`"),
  ("function f {T} (x : Int) : Int from Lean", "1:13: `f` needs a parameter whose type mentions `T`"),
  ("predicate p (f : Int → Bool) from Lean\nroutine g (x : Int) : Bool ensures a: p g := true", "2:41: `g` can't be a value in its own body or contract"),
  ("function f (x : Int) : Int from Lean\nroutine g {Bridge} (x : Bridge) : Int := 1", "2:12: `Bridge` is reserved: choose another name"),
  ("type Nat from Lean\nroutine f (n : Nat) : Int := 1", "2:12: `Nat` comes from Lean, so it can only be used in contracts, laws and invariants"),
  ("type Nat from Lean\nroutine f (x : Int) : List Nat := []", "2:23: `Nat` comes from Lean, so it can only be used in contracts, laws and invariants"),
  ("type Nat from Lean\nroutine f (g : Int → Nat) : Int := 1", "2:12: `Nat` comes from Lean, so it can only be used in contracts, laws and invariants"),
  ("type Nat from Lean\nrecord R\n  n : Nat", "3:3: `Nat` comes from Lean, so it can only be used in contracts, laws and invariants"),
  ("type Nat from Lean\nroutine f {Nat} (x : Nat) : Int := 1", "2:12: `Nat` is reserved: choose another name"),
  ("type Num from Lean\nroutine f {Num} (x : Num) : Int := 1", "2:12: `Num` is a type from Lean: choose another name"),
  ("type Int from Lean", "1:1: `Int` is reserved: choose another name"),
  ("type num from Lean", "1:1: `num` must start with a capital letter, because it is a type"),
  ("type Num from Lean\ntype Num from Lean", "2:1: `Num` is already defined"),
  ("type Num from Lean\nrecord Num\n  x : Int", "2:1: `Num` is already defined"),
  ("type Num := Int", "1:10: expected `from Lean`, or the forms of the type, as in `| Circle (r : Int)`, found `:=`"),
  ("type Set {T} from Lean\nfunction f (s : Set) : Int from Lean", "2:20: expected a type: `Set` takes 1 type, as in `Set Int`, found `)`"),
  ("type Num from Lean\nfunction z (x : Int) : Num from Lean\nroutine f (x : Int) : Int ensures a: [z x = z x] = [true] := x",
    "3:43: a condition that can't be tested can't be in a list"),
  ("type Num from Lean\nfunction z (x : Int) : Num from Lean\nroutine f (x : Int) : Int ensures a: z x = x := x",
    "3:44: expected type Num, but this has type Int"),
  -- Variant types.
  ("type Shape\n  | Circle (r : Int)\nroutine f (s : Shape) : Int := match s with | Square x => x", "3:45: `Shape` has no form `Square`: its forms are `Circle`"),
  ("type Shape\n  | Circle (r : Int)\nroutine f (s : Shape) : Int := match s with | [] => 0", "3:45: `Shape` has no form `[]`: its forms are `Circle`"),
  ("type Shape\n  | Circle (r : Int)\nroutine f (s : Shape) : Int := match s with | Circle x y => x", "3:45: `Circle` has 1 part(s), but this case names 2"),
  ("type Shape\n  | Circle (r : Int)\nroutine f (s : Shape) : Int := match s with | Circle x => x | _ => 0", "3:61: every form already has a case, so `_` would never be used"),
  ("type Shape\n  | Circle (r : Int)\nroutine f (s : Shape) : Int := match s with | _ => 0 | Circle x => x", "3:54: the case `_` already covers this one"),
  ("routine f (xs : List Int) : Int := match xs with | Circle x => x", "1:50: this is a list, so its cases are `[]` and `x :: rest`"),
  ("routine f (x : Int) : Int := match x with | _ => 0", "1:36: `match` needs a list or a variant type, but this has type Int"),
  ("type Shape\n  | Dot\n    invariant\n      never: false", "4:7: `Dot` has no fields, so it can't have an invariant"),
  ("type Shape\n  | circle (r : Int)", "2:5: `circle` must start with a capital letter, because it is a form of a type"),
  ("type Shape\n  | Circle (r : Int)\n  | Circle (x : Int)", "3:5: `Circle` is already a form of `Shape`"),
  ("record Circle\n  r : Int\ntype Shape\n  | Circle (r : Int)\n", "4:5: `Circle` is already defined"),
  ("type Shape\n  | Circle (r : Int)\nrecord Circle\n  r : Int", "3:1: `Circle` is already defined"),
  ("type Shape\n  | Circle (s : Shape)", "1:1: `Shape` needs a form that doesn't contain a `Shape`"),
  ("type Tree\n  | Leaf\n  | Node (kids : Option Tree)", "3:11: `Tree` can contain itself only as a field of type `Tree` or `List Tree`"),
  ("type Tree\n  | Leaf\n  | Node (kids : List (List Tree))", "3:11: `Tree` can contain itself only as a field of type `Tree` or `List Tree`"),
  ("type Tree {T}\n  | Leaf\n  | Node (left : Tree Int) (v : T)", "3:11: `Tree` can contain itself only as a field of type `Tree T` or `List (Tree T)`"),
  ("type Tree\n  | Leaf\n  | Node (f : Int → Tree)", "3:11: `Tree` can contain itself only as a field of type `Tree` or `List Tree`"),
  ("type Rose\n  | Node (kids : List Rose)\nroutine f (x : Int) : Rose := Node []", "accepted"),
  ("type Maybe {T}\n  | Nothing", "1:13: `Maybe` needs a field whose type mentions `T`"),
  ("type Maybe {T}\n  | Nothing\n  | Just (value : T)\nroutine f (x : Int) : Int := match Nothing with | _ => 0",
    "4:36: can't tell what `T` stands for in this `Nothing`"),
  ("type Shape\n  | Circle (r : Int)\nroutine f (x : Int) : Shape := Circle x x", "3:32: `Circle` takes 1 argument(s), but is given 2"),
  ("type Shape\n  | Circle (r : Int)\nroutine f (x : Int) : Shape := Shape { r := x }", "3:32: `Shape` isn't a record: its values are made by its forms, as in `Circle ...`"),
  ("type Shape\n  | Circle (r : Int)\nroutine f (s : Shape) : Int := s.r", "3:34: `Shape` has no field `r`"),
  ("type Option\n  | None", "1:1: `Option` is reserved: choose another name"),
  ("type Maybe\n  | Some (x : Int)", "2:5: `Some` is already defined"),
  ("routine f (x : Int) : Option Int := Some true", "1:42: expected type Int, but this has type Bool"),
  -- `match` in contracts.
  ("type Shape\n  | Circle (r : Int)\n  | Rect (w h : Int)\nroutine f (s : Shape) : Bool ensures a: match s with | Circle _ => true := true",
    "4:41: a `match` outside of code needs a case for each form, and `Rect w h` has none"),
  ("type Shape\n  | Circle (r : Int)\n  | Rect (w h : Int)\nroutine f (s : Shape) : Bool ensures a: match s with | Circle _ => ∀ x : Int, x = x | _ => true := true", "accepted"),
  ("type Shape\n  | Circle (r : Int)\n  | Rect (w h : Int)\nroutine f (s : Shape) : Bool ensures a: match s with | Circle r => r | _ => true := true", "4:77: expected type Int, but this has type Bool"),
  ("type Shape\n  | Circle (r : Int)\n  | Rect (w h : Int)\npredicate p (s : Shape) := match s with | Square r => true | _ => true", "4:41: `Shape` has no form `Square`: its forms are `Circle`, `Rect`"),
  ("routine f (x : Int) : Int ensures a: let y := 1; y = result := x", "1:38: `let` and `assert` can't be used in a contract"),
  -- Nested patterns.
  ("routine f (xs : List Int) : Int := match xs with | a :: b :: rest => a + b | [a] => a | [] => 0", "accepted"),
  ("routine f (xs : List Int) : Int := match xs with | a :: b :: rest => a | x :: [] => x | _ => 0", "accepted"),
  ("routine f (xs : List Int) : Int := match xs with | x :: _ => 1 | [y] => 2 | [] => 0", "1:64: the case `x :: _` already covers this one"),
  ("routine f (xs : List Int) : Int := match xs with | [x] => 1 | x :: y :: r => 2 | [] => 0 | x :: r => 3", "1:90: the cases before this one cover it, so it would never be used"),
  ("routine f (xs : List Int) : Int := match xs with | x :: x :: r => x | _ => 0", "1:57: `x` names two parts of this case"),
  ("type Shape\n  | Circle (r : Int)\nroutine f (s : Shape) : Int := match s with | Circle [] => 0", "3:54: `[]` is a pattern for a list or a variant type, but this part has type Int"),
  ("routine f (xs : List Int) : Int := match xs with | (y :: ys) :: r => y | _ => 0", "1:53: `y :: ys` is a pattern for a list or a variant type, but this part has type Int"),
  ("routine f (xs : List (Option Int)) : Int := match xs with | Some (Some x) :: _ => x | _ => 0", "1:67: `Some x` is a pattern for a list or a variant type, but this part has type Int"),
  ("routine f (xs : List Int) : Bool ensures a: match xs with | [] => true | [x] => true := true", "1:45: a `match` outside of code needs a case for each form, and `_ :: x :: rest` has none"),
  ("routine f (xs : List Int) : Int := match xs with | [] => 0 | [x, y => 1", "1:68: expected `]`, found `=>`"),
  ("routine f (xs : List Int) : Int := match xs with | [] => 0 | x :: rest => match rest with | [] => x | y :: _ => y | [z] => z", "1:115: the case `x :: rest` already covers this one")]

def errorFor (src : String) : String :=
  match parseFile src >>= checkFile "Test" with
  | .ok _ => "accepted"
  | .error e => s!"{e.pos.line}:{e.pos.col}: {e.message}"

structure Failures where
  count : IO.Ref Nat

def Failures.expect (f : Failures) (what wanted got : String) : IO Unit := do
  unless wanted == got do
    f.count.modify (· + 1)
    IO.println s!"FAILED {what}\n  wanted: {wanted}\n  got:    {got}"

def Failures.expectPart (f : Failures) (what part got : String) : IO Unit :=
  if (got.splitOn part).length > 1 then pure () else f.expect what s!"... {part} ..." got

/-- Copy a project next to the original, so that its relative paths still work. -/
def copyProject (dir copy : String) : IO Unit := do
  discard <| IO.Process.run { cmd := "rm", args := #["-rf", copy] }
  discard <| IO.Process.run { cmd := "cp", args := #["-r", dir, copy] }

def edit (file old new : String) : IO Unit := do
  let text ← IO.FS.readFile file
  if (text.splitOn old).length == 1 then throw (IO.userError s!"{file} doesn't contain {old}")
  IO.FS.writeFile file (text.replace old new)

/-- What `leafel status` says of each routine and record: its module, its name (`record R`
for a record), and whether it is verified. -/
def statusMarks (status : String) : List (String × String × Bool) := Id.run do
  let mut module := ""
  let mut out := []
  for line in status.splitOn "\n" do
    if line.startsWith "src/" then module := ((line.drop 4).toString.splitOn ".").head!
    else if line.startsWith "  ✓ " || line.startsWith "  ✗ " then
      out := out ++ [(module, ((line.drop 4).toString.splitOn " (").head!, line.startsWith "  ✓ ")]
  return out

/-- The routines and records that a source file marks as not expected to verify: one of the
comment lines just above them starts with `-- ✗`. -/
def markedWrong (src : String) : List String := Id.run do
  let mut comments : List String := []
  let mut out := []
  for line in src.splitOn "\n" do
    if line.startsWith "--" then comments := comments ++ [line] else
    if comments.any (·.startsWith "-- ✗") then
      match line.splitOn " " with
      | "routine" :: name :: _ => out := out ++ [name]
      | "record" :: name :: _ => out := out ++ [s!"record {name}"]
      | "type" :: name :: _ => out := out ++ [s!"type {name}"]
      | _ => pure ()
    comments := []
  return out

def main : IO UInt32 := do
  let f : Failures := { count := ← IO.mkRef 0 }
  for (src, message) in rejected do f.expect src message (errorFor src)

  let bin := (← IO.currentDir) / ".lake" / "build" / "bin" / "leafel"
  let run (dir : String) (args : List String) : IO String := do
    let out ← IO.Process.output { cmd := bin.toString, args := args.toArray, cwd := some dir }
    return (out.stdout ++ out.stderr).trimAscii.toString

  -- Odd programs: everything generated must compile, proved or not.
  let odd := "tests/project-copy"
  copyProject "tests/project" odd
  for (m, e, value) in [
      ("Basics", "careless 4 0", "contract violation: division by zero"),
      -- Only the calls in the expression itself are tested.
      ("Basics", "careless (-4) 1", "-6"),
      ("Basics", "half (-4)", "contract violation: half requires x_nonneg: x >= 0"),
      ("Basics", "1 + half (half 2 - 3)", "contract violation: half requires x_nonneg: x >= 0"),
      ("Basics", "wrongAbs (-3)", "contract violation: wrongAbs ensures nonneg: result ≥ 0"),
      ("Basics", "assert small: 2 < 1; 5", "contract violation: the expression asserts small: 2 < 1"),
      ("Matches", "forgetful []", "contract violation: forgetful has no case for []"), ("Matches", "forgetful [\"b\"]", "\"ab\""),
      ("Matches", "match [1] with | [] => 2", "contract violation: the expression has no case for x :: rest"),
      ("Matches", "first []", "contract violation: first requires nonempty: xs ≠ []"),
      ("Matches", "omissions 1 [2, 3]", "6"),
      ("Matches", "pairSum [1, 2, 3]", "5"), ("Matches", "secondOf [1]", "contract violation: secondOf has no case for []"),
      ("Variants", "firstSome [None, Some 3]", "3"), ("Variants", "isLeafNode (Node Leaf 1 Leaf)", "true"), ("Generics", "idents false 5", "false"), ("Generics", "appends true 0", "[true, true, false]"),
      ("Generics", "flips [1, -1]", "[[true, false]]"), ("Generics", "containsFlag true [false]", "false"), ("Generics", "ident (1 - 2)", "-1"),
      ("Generics", "append [] [\"a\"]", "[\"a\"]"), ("Generics", "constant isPositive 1 2", "true"), ("Generics", "mapAny same [1, 2]", "[1, 2]"), ("Generics", "idents2 false 3", "[false]"),
      ("Generics", "guarded [true]", "1"), ("Matches", "nested [5] [6]", "1"), ("Matches", "inline [] [6]", "0"), ("Matches", "inline [5] []", "1"),
      ("Basics", "middle 3 false", "10"), ("Basics", "numerals 1", "true"), ("Basics", "divides 0 3", "false"),
      ("Basics", "noneOrDivides 0 3", "true"), ("Basics", "shadow 1 2", "6"), ("Basics", "capture 5 [3]", "5"),
      ("Basics", "evens [1, 2, 3, 4]", "[2, 4]"), ("Basics", "quote \"x\"", "\"-/ \\\"x\\\\\""), ("Basics", "1 - 2", "-1"),
      ("Records", "span 3 1", "{ start := 1, stop := 3 }"), ("Records", "(point 4).stop", "4"), ("Records", "{ point 1 with stop := 5 }", "{ start := 1, stop := 5 }"),
      ("Records", "Pos { value := 0 }", "contract violation: the expression makes a Pos, which requires positive: value > 0"),
      ("Records", "posValue (Pos { value := 2 })", "2"), ("Records", "points [1, 2] = [point 1, point 2]", "true"),
      ("Records", "densities [span 1 3, point 2]", "[33, 100]"), ("Records", "longest [span 1 3, span 9 0]", "{ start := 0, stop := 9 }"),
      ("Records", "pointSpan 4", "0"),
      ("Variants", "perimeter (Rect 2 3)", "10"), ("Variants", "Rect 1 2", "Rect 1 2"),
      ("Variants", "Circle 0", "contract violation: the expression makes a Circle, which requires positive: r > 0"),
      ("Variants", "width Dot", "contract violation: width has no case for Dot"),
      ("Variants", "firstShape [Dot]", "Just Dot"), ("Variants", "[Just (Rect 1 2), Nothing]", "[Just (Rect 1 2), Nothing]"),
      ("Variants", "orElse Nothing 3", "3"), ("Variants", "isRound (Circle 1)", "true"), ("Variants", "sameShape Dot (Rect 1 1)", "false"),
      ("Variants", "find [1, 2] 2", "Some 2"), ("Variants", "find [1, 2] 3", "None"), ("Variants", "halves 5", "Halves 5 2"),
      ("Variants", "match Just 1 with | Nothing => 0 | Just x => x", "1"),
      ("Variants", "insert (insert Leaf 2) 1", "Node (Node Leaf 1 Leaf) 2 Leaf"),
      ("Variants", "size (mirror (insert (insert Leaf 2) 1))", "2"),
      ("Variants", "roseTotal [Branch 1 [Branch 2 [], Branch 3 []]]", "6"),
      ("Variants", "Branch 1 [Branch 2 [], Branch 3 []]", "Branch 1 [Branch 2 [], Branch 3 []]"),
      ("Variants", "sameRose (Branch 1 []) (Branch 1 [Branch 2 []])", "false"),
      ("Variants", "evalAll [Add (Num 1) (Sum [Num 2, Num 3])]", "6"),
      ("Variants", "Sum []", "contract violation: the expression makes a Sum, which requires nonempty: terms ≠ []"),
      ("Order", "twice 3", "6"), ("Order", "contains (pair 5) 4", "true"), ("Order", "contains (pair 5) 3", "false"),
      ("Variants", "halfOf (Just 6)", "3"), ("Variants", "isCircle Dot", "false"),
      ("Variants", "halfOf (Just (-2))", "contract violation: halfOf requires nonneg: match m with | Just v => v ≥ 0 | Nothing => true"),
      ("Variants", "Join Empty (-1) Empty", "contract violation: the expression makes a Join, which requires nonneg: count ≥ 0"),
      ("Records", "swapPair (pairUp 1 (point 2))", "{ first := { start := 2, stop := 2 }, second := 1 }"),
      ("Records", "Tagged { tag := \"t\", items := [2], main := 1 }", "contract violation: the expression makes a Tagged, which requires member: main ∈ items"),
      ("Records", "relabel (Pair { first := true, second := [\"a\"] }) 5", "{ first := 5, second := [\"a\"] }"),
      ("Records", "samePair (Pair { first := 1, second := \"a\" }) (pairOf 1 \"a\")", "true"),
      ("Records", "firsts [pairUp 1 (point 2)]", "[1]"), ("Records", "noSpans 3", "{ first := 3, second := [] }"),
      -- Functions as values: in lists, in records and as results.
      ("Functions", "applyAll [half, double] 4", "[2, 8]"), ("Functions", "halfAndDouble 6", "[3, 12]"),
      ("Functions", "picked true 3", "6"), ("Functions", "picked false 3", "9"), ("Functions", "pick true", "<function>"),
      ("Functions", "compareWith (intOrder 0) 2 1", "false"), ("Functions", "applyFirst [double, half] 5", "10"),
      ("Functions", "length (picks [true, false])", "2"), ("Functions", "intOrder 0", "{ le := <function> }"),
      -- `allows` can't be tested, so nothing stops `half` here.
      ("Functions", "applyAll [half] (-2)", "[-1]"),
      -- An invariant that calls routines can't be tested.
      ("Records", "halve 4", "{ whole := 4, part := 2 }"), ("Records", "Careless { low := -3 }", "{ low := -3 }"),
      -- What comes from Lean is in contracts, which code never sees, so they can't be tested.
      ("Bridged", "double 3", "6"), ("Bridged", "smallest [3, 1]", "3"), ("Bridged", "ground 0", "{ steps := [] }")] do
    let out ← run odd ["eval", m, e]
    f.expect s!"{m}: {e}" value ((out.splitOn "\n").getLast!)
  discard <| run odd ["prove"]
  let status ← run odd ["status"]
  -- Each routine and record verifies unless its source marks it with ✗.
  let reported := statusMarks status
  for entry in ← System.FilePath.readDir "tests/project/src" do
    let m := entry.path.fileStem.get!
    let wrong := markedWrong (← IO.FS.readFile entry.path)
    let here := reported.filter (·.1 == m)
    if here.isEmpty then f.expect s!"status of {m}" "reported" "missing"
    for (_, name, ok) in here do
      f.expect s!"status of {m}: {name}" (if wrong.contains name then "✗" else "✓") (if ok then "✓" else "✗")
    for name in wrong do
      unless here.any (·.2.1 == name) do f.expect s!"status of {m}: {name}" "reported" "missing"

  f.expectPart "callee's body" "✗ lawless (0/1 theorems)" status
  f.expectPart "calls in contracts" "✗ careful (2/3 theorems)" status
  f.expectPart "calls in contracts" "unproved: `careful` calls `half`, which requires `x_nonneg: x >= 0`" status
  f.expectPart "parameter's result" "✗ halfOf (2/3 theorems)" status
  f.expectPart "defined everywhere" "unproved: `allHalves` calls `map`, which requires `allows triple`" status
  f.expectPart "wrong argument" "✗ wrongInverse (3/4 theorems)" status
  f.expectPart "guards" "✗ unguarded (0/8 theorems)" status
  f.expectPart "guards" "not automatic: the call to `half` at" ((status.splitOn "unguarded.constant").getLast!)
  f.expectPart "guards" "x ≥ 0 ∧ y ≥ 0 ∧ sameHalf x y = true → sameHalf y x = true"
    (← IO.FS.readFile s!"{odd}/Generated/Laws/Theorems.lean")
  -- A disallowed `x` must not count as a witness.
  f.expectPart "guards" "∃ x : Int, x ≥ 0 ∧ half x = -5" (← IO.FS.readFile s!"{odd}/Generated/Laws/Theorems.lean")

  -- Only the third call to `half` is to blame.
  f.expectPart "blame" "Basics.halves.calls_half.x_nonneg\n        not automatic: the call to `half` at 139:30\n  ✓" status

  f.expectPart "terminates" "unproved: `forever` terminates: some measure of its arguments gets smaller whenever it calls itself\n        Basics.forever.terminates\n        not automatic: the call to `forever` at 27:6" status

  f.expectPart "invariant" "unproved: `moved` makes a `Track`, which requires `covered: main ∈ spans`" status
  f.expectPart "generic invariant" "unproved: `emptied` makes a `Tagged`, which requires `nonempty: items ≠ []`" status

  -- The calls in an invariant must be allowed, and that is up to the record.
  f.expectPart "invariant calls" "routines and 3 of 4 records verified" status
  f.expectPart "invariant calls" "✗ record Careless (0/1 theorems)\n      src/Records.leafel:382:12: unproved: the invariant of `Careless` calls `half`, which requires `x_nonneg: x >= 0`\n        Records.Careless.calls_half.x_nonneg\n        not automatic: the call to `half` at 382:12\n      relies on `wrongAbs`, which isn't verified" status
  -- A field named after a function in the theorem is renamed there.
  f.expectPart "invariant calls" "∀ atMost' : Int,\n  ∀ span : Span," (← IO.FS.readFile s!"{odd}/Generated/Records/Theorems.lean")

  f.expectPart "omitted case" "`forgetful` omits the case `[]`, so it must be impossible\n        Matches.forgetful.omits.nil\n        not automatic: the `match` at" status
  f.expectPart "omitted form" "`width` omits the case `Dot`, so it must be impossible\n        Variants.width.omits.Dot" status
  f.expectPart "form invariant" "unproved: `badCircle` makes a `Circle`, which requires `positive: r > 0`" status
  f.expectPart "form invariant calls" "40 of 45 routines and 1 of 2 types verified" status
  f.expectPart "form invariant calls" "✗ type Careless (0/1 theorems)" status
  f.expectPart "size measure" "✓ treePerimeter (" status
  f.expectPart "size through a list" "✓ evalAll (" status
  f.expectPart "call in a case" "unproved: `carelessHalf` calls `half`, which requires `nonneg: x ≥ 0`" status
  f.expectPart "any order" "src/Order.leafel: 7 of 8 routines verified" status
  f.expectPart "recursive invariant" "unproved: `unsorted` makes a `Node`, which requires `ordered: below l k ∧ above r k`" status
  f.expectPart "no smaller part" "`spin` terminates: some measure of its arguments gets smaller whenever it calls itself" status

  -- The example verifies, and stops verifying when someone meddles with it.
  let demo := "examples/demo-copy"
  let reset := copyProject "examples/demo" demo
  let proofs := s!"{demo}/Proofs/Demo.lean"
  reset
  f.expectPart "verify" "leanchecker accepts" (← run demo ["verify"])
  edit s!"{demo}/Generated/Demo/Theorems.lean" "a % r_2 = 0" "True"
  f.expectPart "edited theorem" "Theorems.lean isn't what src/Demo.leafel generates" (← run demo ["verify"])
  reset
  edit proofs "  exact Int.dvd_add (Int.dvd_mul_of_dvd_left hb) hr" "  sorry"
  f.expectPart "sorry" "Demo.gcd.Correct isn't proved" (← run demo ["verify"])
  reset
  let goal := "Demo.gcd.divides_a"
  edit proofs s!"theorem {goal}.proof" s!"axiom cheat : {goal}\ntheorem {goal}.proof : {goal} := cheat\ntheorem unused"
  f.expectPart "extra axiom" "Demo.gcd.Correct isn't proved" (← run demo ["verify"])
  reset
  -- Changing the code breaks the proofs that depended on it, and only those.
  edit s!"{demo}/src/Demo.leafel" "if x < 0 then -x else x" "if x < 5 then -x else x"
  let status ← run demo ["status"]
  f.expectPart "changed code" "broken: `abs` ensures `nonnegative: result ≥ 0`" status
  f.expectPart "changed code" "relies on `abs`, which isn't verified" status
  f.expectPart "changed code" "✓ gcd" status
  -- A body that breaks its own laws is to blame, and not the routines that rely on them.
  reset
  edit s!"{demo}/src/Demo.leafel" "  := a ≤ b" "  := a < b"
  let status ← run demo ["status"]
  f.expectPart "changed law" "✗ le (2/4 theorems)" status
  f.expectPart "changed law" "broken: `le` satisfies `reflexive: reflexive le`" status
  f.expectPart "changed law" "✗ lt (2/2 theorems)\n      relies on `le`, which isn't verified" status
  f.expectPart "caller" "✗ greatest (5/5 theorems)\n      relies on `le`, which isn't verified" status
  -- Without those laws, `le` is fine, but `lt` has a law that sees the body of `le`.
  for law in ["reflexive", "total"] do edit s!"{demo}/src/Demo.leafel" s!"    {law}: {law} le\n" ""
  let status ← run demo ["status"]
  f.expectPart "law that sees a body" "✓ le (2/2 theorems)" status
  f.expectPart "law that sees a body" "broken: `lt` satisfies `opposite_of_le:" status
  -- `greatest` needs the laws of `le`, whatever its body says.
  reset
  edit s!"{demo}/src/Demo.leafel" "    total: total le\n" ""
  f.expectPart "missing law" "broken: `greatest` ensures `upper_bound:" (← run demo ["status"])
  reset
  edit proofs "theorem Demo.lt.opposite_of_le.proof : Demo.lt.opposite_of_le := by\n  leafel_auto" "theorem Demo.lt.opposite_of_le.proof : Demo.lt.opposite_of_le := by\n  sorry"
  f.expectPart "law with sorry" "Demo.lt.Lawful isn't proved" (← run demo ["verify"])
  reset
  let goal := "Demo.Scores.calls_largest.nonempty"
  edit proofs s!"theorem {goal}.proof : {goal} := by\n  leafel_auto" s!"theorem {goal}.proof : {goal} := by\n  sorry"
  f.expectPart "record with sorry" s!"{goal} isn't proved" (← run demo ["verify"])
  -- `status --json` describes the source without touching the project's files.
  reset
  let theorems ← IO.FS.readFile s!"{demo}/Generated/Demo/Theorems.lean"
  let json ← run demo ["status", "--json"]
  f.expectPart "json" "\"state\": \"checked\"" json
  f.expectPart "json, records" "\"owner\": \"Scores\"" json
  edit s!"{demo}/src/Demo.leafel" "if x < 0 then -x else x" "if x < 5 then -x else x"
  f.expectPart "json, stale" "\"state\": \"stale\"" (← run demo ["status", "--json"])
  edit s!"{demo}/src/Demo.leafel" "if x < 5 then" "if x then"
  f.expectPart "json, invalid" "expected type Bool, but this has type Int" (← run demo ["status", "--json"])
  f.expect "json, unchanged" theorems (← IO.FS.readFile s!"{demo}/Generated/Demo/Theorems.lean")
  -- A new branch and a new clause leave the handwritten proof of `gcd` alone.
  -- What comes from Lean has to be defined, and isn't proved while it uses `sorry`.
  let bridge := s!"{demo}/Bridge/Demo.lean"
  reset
  edit bridge "abbrev gcdOf (a b : Int) : Int := Int.gcd a b\n" ""
  let missing := "Bridge/Demo.lean doesn't define `gcdOf`, which src/Demo.leafel declares `from Lean`. Add a definition with the declared type, such as:\n\nnamespace Demo.Bridge\n\nabbrev gcdOf (a : Int) (b : Int) : Int :=\n  sorry\n\nend Demo.Bridge"
  f.expectPart "missing from Lean" missing (← run demo ["status"])
  let json ← run demo ["status", "--json"]
  f.expectPart "missing from Lean, json" "\"state\": \"invalid\"" json
  f.expectPart "missing from Lean, json" "\"line\": 212" json
  -- A type with type parameters has to say which of its values are valid.
  reset
  let bagValidity := (((← IO.FS.readFile bridge).splitOn "/-- A bag is valid").getD 1 "").splitOn "abbrev contents"
  edit bridge s!"/-- A bag is valid{bagValidity.head!}" ""
  let unvalidated := "Bridge/Demo.lean doesn't say which values of the type `Bag` are valid. Give it instances of `Leafel.Valid` and `Leafel.AllValid`, such as:\n\nnamespace Demo.Bridge\n\n/-- Which values are valid: usually those whose parts of type `T` are. -/\ninstance {T : Type} [Leafel.Valid T] : Leafel.Valid (Bag T) :=\n  sorry\n\n/-- All are when all values of type `T` are. -/\ninstance {T : Type} [Leafel.Valid T] [Leafel.AllValid T] : Leafel.AllValid (Bag T) :=\n  sorry\n\nend Demo.Bridge"
  f.expectPart "validity from Lean" unvalidated (← run demo ["status"])
  f.expectPart "validity from Lean, json" "\"line\": 256" (← run demo ["status", "--json"])
  reset
  edit bridge ":= Int.gcd a b" ":= sorry"
  let status ← run demo ["status"]
  f.expectPart "sorry from Lean" "src/Demo.leafel: 24 of 25 routines and 1 of 1 records verified\n  src/Demo.leafel:212:1: `gcdOf` uses `sorry` in Bridge/Demo.lean, so nothing that mentions it is proved" status
  f.expectPart "sorry from Lean" "✗ euclid (3/4 theorems)" status
  f.expectPart "sorry from Lean, json" "\"leanSorry\":\n  [{\"name\": \"gcdOf\"" (← run demo ["status", "--json"])
  -- The hand-written proof of `euclid` no longer compiles.
  f.expectPart "sorry from Lean" "`lake build Generated Proofs` failed" (← run demo ["verify"])
  reset
  edit s!"{demo}/src/Demo.leafel" "  := if b = 0 then a else gcd b" "  := if a = b then a else if b = 0 then a else gcd b"
  edit s!"{demo}/src/Demo.leafel" "    divides_a: a" "    at_least_one: result ≥ 1\n    divides_a: a"
  discard <| run demo ["prove"]
  f.expectPart "new branch" "all 25 routines are correct, and the calls in 1 invariant are allowed" (← run demo ["verify"])

  -- The calculator verifies, with laws that take induction, all proved automatically. A
  -- wrong compiler or optimizer breaks the law that says it is right.
  let calculator := "examples/calc-copy"
  let reset := copyProject "examples/calc" calculator
  let source := s!"{calculator}/src/Calculator.leafel"
  reset
  f.expectPart "calc verify" "leanchecker accepts" (← run calculator ["verify"])
  IO.FS.writeFile s!"{calculator}/Proofs/Calculator.lean" "import Generated.Calculator.Theorems\nimport Leafel.Prove\n"
  f.expectPart "calc prove" "added 10 proof(s); 0 left for you" (← run calculator ["prove"])
  f.expectPart "calc proved" "all 7 routines are correct" (← run calculator ["verify"])
  reset
  edit source "compile l ++ compile r ++ [Apply o]" "compile r ++ compile l ++ [Apply o]"
  f.expectPart "calc, operands swapped" "broken: `compile` satisfies `correct:" (← run calculator ["status"])
  reset
  edit source "           | None => Bin o l2 r2" "           | None => Num 0"
  f.expectPart "calc, failure folded" "broken: `fold` satisfies `same:" (← run calculator ["status"])
  for dir in [odd, demo, calculator] do discard <| IO.Process.run { cmd := "rm", args := #["-rf", dir] }

  let n ← f.count.get
  IO.println (if n == 0 then "all tests passed" else s!"{n} test(s) failed")
  return if n == 0 then 0 else 1
