import StrongColoring.Proof.Wiring

/-!
# The two local contractions in characteristic two

The nonzero binary vectors are (1,0), (0,1), (1,1). For an open wire
we use the pairing with coefficients 1,0,1,1 in row-major order.
Its two rank-one summands need one bit each per allowed assignment.
The high bits simultaneously test all subsets of slots for closure.
-/

namespace Proof.ParityCert

open Wiring

inductive Group where
  | triple
  | marked

def Group.size : Group → ℕ
  | .triple => 3
  | .marked => 6

def Group.choices : Group → ℕ
  | .triple => 6
  | .marked => 8

/-- Permutations on a triple, or the independent orders of the three
complementary pairs. The pairs are numbered by their omitted colour. -/
def paint (g : Group) (j x : ℕ) : ℕ :=
  match g with
  | .triple => (j + (if j < 3 then x else 2 - x)) % 3
  | .marked => (x / 2 + (if j.testBit (x / 2) ^^ (x % 2 == 1) then 2 else 1)) % 3

def vector (c : ℕ) (i : Bool) : Bool := (c == 2) || (c == i.toNat)

def tripleTerm (j : ℕ) (a b c d e f : Bool) : Bool :=
  let v := fun x => vector (paint .triple j x)
  v 0 a && v 0 b && v 1 c && v 1 d && v 2 e && v 2 f

/-- Equality of all 64 tensor entries. Multiplication is conjunction and
addition is exclusive or. -/
theorem six_leg_expansion : ∀ a b c d e f : Bool,
    (tripleTerm 0 a b c d e f ^^ tripleTerm 1 a b c d e f ^^
      tripleTerm 2 a b c d e f ^^ tripleTerm 3 a b c d e f ^^
      tripleTerm 4 a b c d e f ^^ tripleTerm 5 a b c d e f) =
    (((a != d) && (b != f) && (c != e)) ^^
     ((a != e) && (b != d) && (c != f)) ^^
     ((a != e) && (b != f) && (c != d))) := by decide +kernel

def left (c : ℕ) (b : Bool) : Bool := vector c b

def right (c : ℕ) (b : Bool) : Bool :=
  if b then vector c false ^^ vector c true else vector c false

theorem end_test : ∀ i j : Fin 3,
    ((left i false && right j false) ^^ (left i true && right j true)) =
      (j.val != (i.val + 1) % 3) := by decide +kernel

/-- On a pair in increasing order, the last two labels denote the free ends.
The directly paired ends have total weight one. -/
def test (g : Group) (x y i : ℕ) : Bool :=
  if i < 16 then
    let j := i % 8
    let b := decide (8 ≤ i)
    decide (j < g.choices) &&
      (if y < g.size then paint g j x != paint g j y
       else if x ≥ g.size then !b
       else if y = g.size then left (paint g j x) b else right (paint g j x) b)
  else
    let s := i - 16
    decide (s < 2 ^ g.size) && (s.testBit x == s.testBit y)

def pack (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => pack p k ||| (p k).toNat <<< k

def mask (g : Group) (x y : ℕ) : ℕ :=
  pack (test g (min x y) (max x y)) 80

def parity16 (z : ℕ) : Bool :=
  let a := z ^^^ (z >>> 8)
  let b := a ^^^ (a >>> 4)
  let c := b ^^^ (b >>> 2)
  ((c ^^^ (c >>> 1)) &&& 1) == 1

def valid (z : ℕ) : Bool := parity16 z == (z >>> 16 == 1)

def legs (g : Group) : List ℕ :=
  ((List.range g.size).flatMap fun i => [i, i]) ++ [g.size, g.size + 1]

def verify (g : Group) : ℕ := scan (mask g) valid (g.size + 1) (legs g) 0 (2^80 - 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem triple_check : verify .triple = 10 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem marked_check : verify .marked = 1642 := by decide +kernel

end Proof.ParityCert
