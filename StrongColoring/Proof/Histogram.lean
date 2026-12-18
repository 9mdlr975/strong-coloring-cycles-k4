import StrongColoring.Proof.Words

/-!
# Prefix multiplicities

Store four colour counts in five bits each. A proposed next cycle can be
discarded only if some colour is already too frequent, or if even all
remaining positions could not bring a colour up to its lower bound.
-/

namespace Proof.Packed

open Kempe

def census : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, w => (1 <<< (5*(w &&& 3))) + census k (w >>> 2)

def fourCounts (l : List Colour) : ℕ :=
  l.count 0 + 32 * (l.count 1 + 32 * (l.count 2 + 32 * l.count 3))

theorem fourCounts_cons (c : Colour) (l : List Colour) :
    fourCounts (c::l) = (1 <<< (5*c.val)) + fourCounts l := by
  have eq : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 :=
    (by decide : ∀ a : Colour, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) _
  rcases eq with rfl | rfl | rfl | rfl <;>
    simp only [fourCounts,List.count_cons,beq_iff_eq] <;>
    simp +decide [Colour,Nat.one_shiftLeft] <;> omega

theorem census_spec (n w : ℕ) : census n w = fourCounts (digits n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [digits_succ, fourCounts_cons, census, ih]
    rfl

theorem count_field {l : List Colour} (hl : l.length ≤ 20) (i : Colour) :
    field (fourCounts l) (5*i.val) 5 = l.count i := by
  have h (a : Colour) : l.count a ≤ 20 := List.count_le_length.trans hl
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
    (by decide : ∀ a : Colour, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) _
  rcases eq with rfl | rfl | rfl | rfl <;>
    rw [field, cut_mod, Nat.shiftRight_eq_div_pow, fourCounts] <;>
    simp +decide [Colour] <;> omega

def feasible (n left counts : ℕ) : Bool :=
  let ok := fun i =>
    let a := (counts >>> i) &&& 31
    a ≤ (n+3)/4 && n/4 ≤ a + left
  ok 0 && ok 5 && ok 10 && ok 15

theorem fourCounts_append (l r : List Colour) :
    fourCounts (l ++ r) = fourCounts l + fourCounts r := by
  simp only [fourCounts, List.count_append]
  omega

theorem feasible_of_within {n : ℕ} {u v : Rings Colour} (h : Within n (u ++ v))
    (hl : u.flatten.length ≤ 20) :
    feasible n v.flatten.length (fourCounts u.flatten) = true := by
  have aux (i : Colour) :
      let a := (fourCounts u.flatten >>> (5*i.val)) &&& 31
      (decide (a ≤ (n+3)/4) && decide (n/4 ≤ a + v.flatten.length)) = true := by
    change (decide (field (fourCounts u.flatten) (5*i.val) 5 ≤ _) &&
      decide (_ ≤ field (fourCounts u.flatten) (5*i.val) 5 + _)) = true
    rw [count_field hl,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    have hm := h i
    rw [List.flatten_append, List.count_append] at hm
    have hp : v.flatten.count i ≤ v.flatten.length := List.count_le_length
    omega
  simp only [feasible, Bool.and_eq_true] at *
  exact ⟨⟨⟨aux 0,aux 1⟩,aux 2⟩,aux 3⟩

end Proof.Packed
