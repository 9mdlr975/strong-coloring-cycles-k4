import StrongColoring.Proof.TerminalPairs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Balancing a terminal word

A surplus class has an unpaired terminal. Switching it decreases the
sum of squares whenever the two multiplicities differ by at least two.
-/

namespace Proof.Kempe

variable {J : Type} {w : J → Colour}

def Balanced (w : J → Colour) : Prop :=
  ∀ a b, (classOf w a).ncard ≤ (classOf w b).ncard + 1

noncomputable def energy (w : J → Colour) : ℕ :=
  ∑ a, (classOf w a).ncard * (classOf w a).ncard

private theorem energy_split (w : J → Colour) {a b : Colour} (hab : a ≠ b) :
    energy w = (classOf w a).ncard * (classOf w a).ncard +
      ((classOf w b).ncard * (classOf w b).ncard +
        ∑ i ∈ (Finset.univ.erase a).erase b, (classOf w i).ncard * (classOf w i).ncard) := by
  rw [Finset.add_sum_erase _ (fun i => (classOf w i).ncard * (classOf w i).ncard) (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.add_sum_erase _ (fun i => (classOf w i).ncard * (classOf w i).ncard) (Finset.mem_univ a)]
  rfl

variable [Finite J]

theorem single_decrease {a b : Colour} {j : J} (hj : w j = b)
    (hlt : (classOf w a).ncard + 1 < (classOf w b).ncard) :
    energy (changeAt a b {j} w) < energy w := by
  classical
  have hab : a ≠ b := by rintro rfl; omega
  let v := changeAt a b {j} w
  have same (i) (hi : i ≠ j) : v i = w i := by simp [v, changeAt, hi]
  have new : v j = a := by simp [v, changeAt, hj]
  have old : j ∈ classOf w b := hj
  have inc : (classOf v a).ncard = (classOf w a).ncard + 1 := by
    have h : classOf v a = insert j (classOf w a) := by
      ext i
      by_cases h : i = j
      · simp [h, classOf, new]
      · simp [classOf, same i h, h]
    rw [h, Set.ncard_insert_of_notMem (show j ∉ classOf w a from fun e => hab (Eq.trans (Eq.symm e) hj))]
  have dec : (classOf v b).ncard + 1 = (classOf w b).ncard := by
    have h : classOf v b = classOf w b \ {j} := by
      ext i
      by_cases h : i = j
      · simp [h, classOf, new, hab]
      · simp [classOf, same i h, h]
    rw [h, Set.ncard_sdiff_singleton_add_one old]
  let rest (z : J → Colour) := ∑ i ∈ (Finset.univ.erase a).erase b,
    (classOf z i).ncard * (classOf z i).ncard
  have he : rest v = rest w := by
    unfold rest
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hia := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hib := (Finset.mem_erase.mp hi).1
    have h : classOf v i = classOf w i := by
      ext k
      by_cases hk : k = j
      · simp [classOf, hk, hj, new, Ne.symm hia, Ne.symm hib]
      · simp [classOf, same k hk]
    rw [h]
  unfold rest at he
  change energy v < energy w
  rw [energy_split v hab, energy_split w hab, inc, ← dec, he]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem balanced_exists {P : (J → Colour) → Prop} (hp : CanSwitch P)
    (h : ∃ w, P w) : ∃ w, P w ∧ Balanced w := by
  classical
  obtain ⟨w,hw,hmin⟩ := Set.Finite.exists_minimalFor energy {w | P w} (Set.toFinite _) h
  refine ⟨w,hw,?_⟩
  intro b a
  by_contra! hlt
  have hab : a ≠ b := by rintro rfl; omega
  obtain ⟨f,hf,hs⟩ := hp w hw a b hab (by omega)
  have hn : ¬classOf w b ⊆ f '' classOf w a := by
    intro he
    have hle := Set.ncard_le_ncard he
    rw [hf.inj.ncard_image] at hle
    omega
  obtain ⟨j,hj,hf'⟩ := Set.not_subset.mp hn
  have hsw := hs {j} (by
    intro i hi
    constructor
    · rintro rfl
      exact (hab (Eq.trans (Eq.symm hi) hj)).elim
    · intro e
      exact (hf' ⟨i,hi,e⟩).elim)
  have he := single_decrease (w := w) (j := j) hj hlt
  exact he.not_ge (hmin hsw he.le)

theorem Balanced.bounds (h : Balanced w) (a : Colour) :
    Nat.card J / 4 ≤ (classOf w a).ncard ∧
      (classOf w a).ncard ≤ (Nat.card J + 3) / 4 := by
  classical
  let _ := Fintype.ofFinite J
  let count := fun i => (classOf w i).ncard
  let t := Finset.univ.erase a
  have ht : t.card = 3 := by simp [t, Colour]
  have total : count a + ∑ i ∈ t, count i = Nat.card J := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    have e := ncard_fibres w Finset.univ
    simp only [Finset.mem_univ, Set.ofPred_true, Set.ncard_univ] at e
    exact e.symm
  have hu := t.sum_le_card_nsmul count (count a + 1) (fun i _ => h i a)
  have hl := t.card_nsmul_le_sum count (count a - 1) (fun i _ => Nat.sub_le_iff_le_add.mpr (h a i))
  rw [ht, smul_eq_mul] at hu hl
  change count a + t.sum count = Nat.card J at total
  change Nat.card J / 4 ≤ count a ∧ count a ≤ (Nat.card J + 3) / 4
  omega

end Proof.Kempe
