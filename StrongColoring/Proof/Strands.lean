import StrongColoring.Proof.Contraction
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Contraction on a path

A path segment has only eleven possible states. It is improper, empty,
or proper with two specified endpoint colours. They represent zero, the
alternating form, and the nine rank-one tensors, respectively. Encountering
an ordinary triple in path order leaves two intervening segments. All three
terms of the six-leg expansion reconnect them into a single path.
-/

namespace Proof.Strands

open ParityCert

abbrev Colour := Fin 3
abbrev Strand := Option (Option (Colour × Colour))

def wire : Strand := some none
def span (x y : Colour) : Strand := some (some (x, y))
def point (x : Colour) := span x x

def join : Strand → Strand → Strand
  | none, _ => none
  | some none, y => y
  | _, none => none
  | x, some none => x
  | some (some (a,b)), some (some (c,d)) => if b = c then none else span a d

def flip : Strand → Strand
  | some (some (x,y)) => span y x
  | s => s

@[simp] theorem wire_left (x : Strand) : join wire x = x := rfl

@[simp] theorem wire_right : ∀ x : Strand, join x wire = x := by decide +kernel

theorem join_assoc : ∀ x y z : Strand, join (join x y) z = join x (join y z) := by
  decide +kernel

theorem flip_join : ∀ x y : Strand, flip (join x y) = join (flip y) (flip x) := by
  decide +kernel

def read : List Colour → Strand
  | [] => wire
  | x :: l => join (point x) (read l)

theorem read_append (s t : List Colour) : read (s ++ t) = join (read s) (read t) := by
  induction s with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, read, read, ih, join_assoc]

theorem read_reverse (s : List Colour) : read s.reverse = flip (read s) := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, read_append, read, read, read, ih, flip_join, wire_right]
    rfl

theorem read_cons (x y : Colour) (l : List Colour) :
    read (x :: y :: l) = if x = y then none else join (span x y) (read l) := by
  rw [read, read, ← join_assoc]
  by_cases h : x = y <;> simp [point, span, join, h]

theorem read_proper (l : List Colour) (h : read l ≠ none) : l.IsChain (· ≠ ·) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    cases l with
    | nil => exact .singleton _
    | cons y l =>
      rw [List.isChain_cons_cons]
      refine ⟨by intro he; rw [read_cons, ite_eq_left he] at h; contradiction, ih ?_⟩
      intro he
      apply h
      rw [read, he]
      rfl

def entry : Strand → Bool → Bool → ZMod 2
  | none, _, _ => 0
  | some none, i, j => bit (i != j)
  | some (some (x,y)), i, j => bit (vector x i && vector y j)

def value (s : Strand) : ZMod 2 := entry s false false + entry s true false + entry s true true

theorem value_span : ∀ x y : Colour, value (span x y) = bit (y.val != (x.val + 1) % 3) := by
  decide +kernel

theorem entry_join : ∀ (x y : Strand) (i j : Bool),
    entry (join x y) i j =
      entry x i false * entry y true j + entry x i true * entry y false j := by
  decide +kernel

def triple (j : ℕ) (x : Colour) : Colour :=
  ⟨paint .triple j x, Nat.mod_lt _ (by decide)⟩

theorem triple_inj (j : ℕ) : Function.Injective (triple j) := by
  intro x y h
  have ht : ∀ u v : Fin 3, ∀ k : Fin 3,
      (k.val + u.val) % 3 = (k.val + v.val) % 3 → u = v := by decide
  have he := congrArg Fin.val h
  simp only [triple, paint] at he
  rw [← Nat.mod_add_mod j, ← Nat.mod_add_mod j] at he
  split at he
  · exact ht x y ⟨j%3, Nat.mod_lt _ (by decide)⟩ he
  · have hx : x.val < 3 := x.isLt
    have hy : y.val < 3 := y.isLt
    have hu := ht ⟨2 - x.val, by omega⟩ ⟨2 - y.val, by omega⟩
      ⟨j%3, Nat.mod_lt _ (by decide)⟩ he
    have hh := congrArg Fin.val hu
    change 2 - x.val = 2 - y.val at hh
    apply Fin.ext
    omega

def thread (x y z : Colour) (a b : Strand) (j : ℕ) : Strand :=
  join (point (triple j x)) (join a
    (join (point (triple j y)) (join b (point (triple j z)))))

/-- Entrywise six-leg expansion already contracted against the two intervening
segments. In the three terms we read respectively B, reverse A, then reverse B,
A, then reverse B, reverse A. -/
def contracted (x y z : Colour) (a b : Strand) (i k : Bool) : Prop :=
  let f := fun j => entry (thread x y z a b j) i k
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 =
    entry (join b (flip a)) i k + entry (join (flip b) a) i k +
    entry (join (flip b) (flip a)) i k

instance (x y z : Colour) (a b : Strand) (i k : Bool) :
    Decidable (contracted x y z a b i k) := by unfold contracted; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem contraction_identity : ∀ (x y z : Colour), x ≠ y → x ≠ z → y ≠ z →
    ∀ (a b : Strand) (i k : Bool), contracted x y z a b i k := by
  decide +kernel

/-- Equality of sums of matrices is preserved by arbitrary left and right
contexts, then by the endpoint functional. -/
def Expansion (t : ℕ → Strand) (x y z : Strand) : Prop :=
  ∀ i j, ∑ d ∈ Finset.range 6, entry (t d) i j =
    entry x i j + entry y i j + entry z i j

theorem Expansion.left_mul {t : ℕ → Strand} {x y z : Strand} (h : Expansion t x y z)
    (u : Strand) :
    Expansion (fun d => join u (t d)) (join u x) (join u y) (join u z) := by
  intro i j
  simp only [entry_join, Finset.sum_add_distrib, ← Finset.mul_sum, h _ _, mul_add]
  ac_rfl

theorem Expansion.right_mul {t : ℕ → Strand} {x y z : Strand} (h : Expansion t x y z)
    (u : Strand) :
    Expansion (fun d => join (t d) u) (join x u) (join y u) (join z u) := by
  intro i j
  simp only [entry_join, Finset.sum_add_distrib, ← Finset.sum_mul, h _ _, add_mul]
  ac_rfl

theorem Expansion.apply_value {t : ℕ → Strand} {x y z : Strand} (h : Expansion t x y z) :
    ∑ d ∈ Finset.range 6, value (t d) = value x + value y + value z := by
  simp only [value, Finset.sum_add_distrib, h _ _]
  ac_rfl

theorem reconnect (x y z : Colour) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p a b q : Strand) :
    ∑ d ∈ Finset.range 6, value (join p (join (thread x y z a b d) q)) =
      value (join p (join (join b (flip a)) q)) +
      value (join p (join (join (flip b) a) q)) +
      value (join p (join (join (flip b) (flip a)) q)) := by
  have h : Expansion (thread x y z a b)
      (join b (flip a)) (join (flip b) a) (join (flip b) (flip a)) := by
    intro i j
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact contraction_identity x y z hxy hxz hyz a b i j
  exact ((h.right_mul q).left_mul p).apply_value

end Proof.Strands
