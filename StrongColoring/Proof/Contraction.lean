import StrongColoring.Proof.ParityCert
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# From labelled legs to the parity formula

The first sixteen bits are two copies of the assignment space, one for
each summand of the endpoint functional. Bit `16 + s` tests whether the
subset with binary code `s` is closed along the wires. The empty subset
always passes, so exactly one high bit remains precisely for a single
open path. A self-loop is considered separately and kills both sides.
-/

namespace Proof.ParityCert

open Wiring

def bit (b : Bool) : ZMod 2 := b.toNat

@[simp] theorem bit_true : bit true = 1 := rfl
@[simp] theorem bit_false : bit false = 0 := rfl

theorem bit_add (x y : Bool) : bit (x ^^ y) = bit x + bit y := by
  cases x <;> cases y <;> decide

def survives (g : Group) (m : Wires) (i : ℕ) : Bool :=
  m.all fun e => test g (min e.1 e.2) (max e.1 e.2) i

def scalar (g : Group) (m : Wires) : ZMod 2 :=
  ∑ j ∈ Finset.range 8, (bit (survives g m j) + bit (survives g m (8 + j)))

/-- A nonempty subset of slots with no wire to the complement or to either
end. Such a subset is a union of closed components. -/
def HasClosed (g : Group) (m : Wires) : Prop :=
  ∃ s : ℕ, 0 < s ∧ s < 2 ^ g.size ∧ ∀ e ∈ m, s.testBit e.1 = s.testBit e.2

theorem pack_bit (p : ℕ → Bool) (k i : ℕ) :
    (pack p k).testBit i = (decide (i < k) && p i) := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack, Nat.testBit_or, ih, Nat.testBit_shiftLeft, Nat.testBit_bool_toNat]
    rcases Nat.lt_trichotomy i k with h | rfl | h
    · simp [h, Nat.lt_succ_of_lt h, Nat.not_le.mpr h]
    · simp
    · simp [Nat.not_lt.mpr h.le, Nat.not_lt.mpr h, show i - k ≠ 0 by omega]

theorem meet_bit (g : Group) (m : Wires) (z i : ℕ) :
    (meet (mask g) m z).testBit i =
    (z.testBit i && (decide (i < 80) || m.isEmpty) && survives g m i) := by
  induction m generalizing z with
  | nil => simp [meet, survives]
  | cons e m ih =>
    change (meet (mask g) m (z &&& mask g e.1 e.2)).testBit i = _
    rw [ih, Nat.testBit_and, mask, pack_bit]
    unfold survives
    simp only [List.isEmpty_cons, Bool.or_false, List.all_cons]
    by_cases h : i < 80 <;> simp [h, Bool.and_assoc]

def contraction (g : Group) (m : Wires) := meet (mask g) m (2 ^ 80 - 1)

theorem contraction_bit (g : Group) (m : Wires) (i : ℕ) :
    (contraction g m).testBit i = (decide (i < 80) && survives g m i) := by
  rw [contraction, meet_bit, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 80 <;> simp [h]

theorem parity16_eq (z : ℕ) :
    bit (parity16 z) =
      ∑ j ∈ Finset.range 8, (bit (z.testBit j) + bit (z.testBit (8 + j))) := by
  have hz (x : ℕ) : (x &&& 1 == 1) = x.testBit 0 := by
    rw [Bool.eq_iff_iff]
    simp [Nat.and_one_is_mod, Nat.testBit_zero]
  simp only [parity16, hz, Nat.testBit_xor, Nat.testBit_shiftRight, bit_add,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  ac_rfl

theorem scalar_eq (g : Group) (m : Wires) :
    scalar g m = bit (parity16 (contraction g m)) := by
  rw [parity16_eq, scalar]
  refine Finset.sum_congr rfl ?_
  intro j hj
  replace hj := Finset.mem_range.mp hj
  simp only [contraction_bit, show j < 80 by omega, show 8+j < 80 by omega,
    decide_true, Bool.true_and]

private theorem high (g : Group) (m : Wires) (hn : m ≠ []) (s : ℕ) :
    (contraction g m >>> 16).testBit s = true ↔
      s < 2 ^ g.size ∧ ∀ e ∈ m, s.testBit e.1 = s.testBit e.2 := by
  rw [Nat.testBit_shiftRight, contraction_bit, Bool.and_eq_true, decide_eq_true_eq,
    survives, List.all_eq_true]
  have pair (a b : ℕ) :
      test g (min a b) (max a b) (16+s) = true ↔ s < 2^g.size ∧ s.testBit a = s.testBit b := by
    have h : ¬16 + s < 16 := by omega
    rcases le_total a b with hab | hba
    · simp [test, h, min_eq_left hab, max_eq_right hab]
    · rw [min_eq_right hba, max_eq_left hba]
      simp [test, h]
      exact fun _ => eq_comm
  simp only [pair]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hn
    exact ⟨(h e he).1, fun e he => (h e he).2⟩
  · rintro ⟨hs, h⟩
    refine ⟨?_, fun e he => ⟨hs, h e he⟩⟩
    cases g <;> simp [Group.size] at hs <;> omega

theorem single_path (g : Group) (m : Wires) (hn : m ≠ []) :
    contraction g m >>> 16 = 1 ↔ ¬HasClosed g m := by
  constructor
  · rintro h ⟨s, hs, ht, he⟩
    have hbit := (high g m hn s).mpr ⟨ht, he⟩
    rw [h, Nat.testBit_one_eq_true_iff_self_eq_zero] at hbit
    omega
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Bool.eq_iff_iff, high g m hn, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro ⟨hi, he⟩
      by_contra hn'
      exact h ⟨i, Nat.pos_of_ne_zero hn', hi, he⟩
    · rintro rfl
      exact ⟨Nat.two_pow_pos _, fun e _ => by simp⟩

private theorem leg_counts (g : Group) (i : ℕ) :
    (legs g).count i = if i < g.size then 2 else if i ≤ g.size+1 then 1 else 0 := by
  have h (n : ℕ) : ((List.range n).flatMap fun j => [j, j]).count i =
      if i < n then 2 else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.count_append, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_cons,
        List.count_nil, beq_iff_eq]
      split_ifs <;> omega
  rw [legs, List.count_append, h]
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> omega

private theorem self_loop {g : Group} {m : Wires} (hl : (ends m).Perm (legs g))
    {x : ℕ} (hx : (x,x) ∈ m) : HasClosed g m ∧ scalar g m = 0 := by
  have hp := List.perm_cons_erase hx
  have hc := ((ends_perm hp).symm.trans hl).count_eq x
  simp only [ends_cons, List.count_cons_self, leg_counts] at hc
  have hlt : x < g.size := by split_ifs at hc <;> omega
  have hz : x ∉ ends (m.erase (x,x)) := List.count_eq_zero.mp (by
    rw [ite_eq_left hlt] at hc
    omega)
  constructor
  · refine ⟨2 ^ x, Nat.two_pow_pos _, Nat.pow_lt_pow_right (by decide) hlt, ?_⟩
    intro e he
    rcases List.mem_cons.mp (hp.mem_iff.mp he) with rfl | he
    · rfl
    have h1 : x ≠ e.1 := fun h => hz (List.mem_flatMap.mpr ⟨e, he, by simp [h]⟩)
    have h2 : x ≠ e.2 := fun h => hz (List.mem_flatMap.mpr ⟨e, he, by simp [h]⟩)
    simp [h1, h2]
  · have h (i : ℕ) (hi : i < 16) : survives g m i = false := by
      apply Bool.eq_false_iff.mpr
      intro he
      have hh := List.all_eq_true.mp he (x,x) hx
      simp [test, hi, hlt] at hh
    refine Finset.sum_eq_zero ?_
    intro j hj
    replace hj := Finset.mem_range.mp hj
    rw [h _ (by omega), h _ (by omega), bit_false, add_zero]

open Classical in
theorem SixLegParityCertificates (g : Group) (m : Wires) (hl : (ends m).Perm (legs g)) :
    scalar g m = if HasClosed g m then 0 else 1 := by
  classical
  by_cases hf : Loopless m
  · have hn : m ≠ [] := by
      intro he
      subst m
      have h := hl.length_eq
      cases g <;> simp [ends, legs, Group.size] at h
    have hs (x y : ℕ) : mask g x y = mask g y x := by simp [mask, min_comm, max_comm]
    have ht : verify g < 200000 := by
      cases g
      · rw [triple_check]; decide
      · rw [marked_check]; decide
    have hc : valid (contraction g m) = true :=
      scan_sound _ hs _ _ _ _ _ _ hl hf (fun _ _ => Nat.zero_le _) ht
    rw [valid, beq_iff_eq] at hc
    rw [scalar_eq, hc]
    by_cases h : HasClosed g m
    · have hh := mt (single_path g m hn).mp (not_not.mpr h)
      rw [show (contraction g m >>> 16 == 1) = false from
        Bool.eq_false_iff.mpr (fun e => hh (beq_iff_eq.mp e))]
      simp [h]
    · simp [h, (single_path g m hn).mpr h]
  · unfold Loopless at hf
    push Not at hf
    obtain ⟨x, hx⟩ := hf
    obtain ⟨h, he⟩ := self_loop hl hx
    simp [h, he]

/-- Forget the order of the two legs at every slot but retain the external ends. -/
def slot (g : Group) (i : ℕ) := if i < 2 * g.size then i / 2 else i - g.size

def project (g : Group) (m : Wires) : Wires :=
  m.map fun e => (slot g e.1, slot g e.2)

theorem projected_legs (g : Group) (m : Wires)
    (hm : (ends m).Perm (List.range (2 * g.size + 2))) : (ends (project g m)).Perm (legs g) := by
  have h (t : Wires) : ends (project g t) = (ends t).map (slot g) := by
    induction t with
    | nil => rfl
    | cons e t ih => simp only [project, List.map_cons] at *; rw [ends_cons, ends_cons, ih]; rfl
  rw [h]
  refine (hm.map _).trans ?_
  cases g <;> exact List.Perm.refl _

open Classical in
theorem labelled_parity (g : Group) (m : Wires)
    (hm : (ends m).Perm (List.range (2 * g.size + 2))) :
    scalar g (project g m) = if HasClosed g (project g m) then 0 else 1 :=
  SixLegParityCertificates g _ (projected_legs g m hm)

end Proof.ParityCert
