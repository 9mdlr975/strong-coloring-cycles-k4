import StrongColoring.Proof.Coverage

/-!
# Grouped verification of prefix extensions

Consecutive rows with the same multiplicities share the test for whether
a cycle can follow them. When it can, read one nineteen-bit witness per
row. The outer recursion traverses the entire catalogue in decreasing
order of the index.
-/

namespace Proof.Packed

def survey (lib : Library) (a : Stage) (counts lo width : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, bits =>
    if possible lib a counts k then
      checkRange (fun offset => link lib a (lo+offset) k (field bits (19*offset) 19)) 0 width &&
        survey lib a counts lo width k (bits >>> (19*width))
    else survey lib a counts lo width k bits

def checkGroup (lib : Library) (a : Stage) (counts lo width bits : ℕ) : Bool :=
  checkRange (fun i => census a.pre.sum (a.src.get i) == counts) lo width &&
    survey lib a counts lo width (lib a.k).size bits

theorem survey_sound {lib : Library} {a : Stage} {counts lo width k bits : ℕ}
    (h : survey lib a counts lo width k bits = true) :
    ∀ j, j < k → possible lib a counts j = true →
      ∀ i, lo ≤ i → i < lo+width → ∃ ref, link lib a i j ref = true := by
  induction k generalizing bits with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj hp i hi he
    rw [survey] at h
    split at h
    · rw [Bool.and_eq_true] at h
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
      · exact ih h.2 _ hlt hp i hi he
      · have hg := checkRange_sound h.1 (i-lo) (Nat.zero_le _) (by omega)
        simp only [Nat.add_sub_of_le hi] at hg
        exact ⟨_,hg⟩
    · rename_i hn
      exact ih h j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (by rintro rfl; contradiction)) hp i hi he

theorem group_sound {lib : Library} {a : Stage} {counts lo width bits : ℕ}
    (h : checkGroup lib a counts lo width bits = true) :
    Interval (Routed lib a) lo (lo+width) := by
  rw [checkGroup,Bool.and_eq_true] at h
  intro i hi he j hj hp
  have hc := checkRange_sound h.1 i hi he
  simp only [beq_iff_eq] at hc
  rw [hc] at hp
  exact survey_sound h.2 j hj hp i hi he

end Proof.Packed
