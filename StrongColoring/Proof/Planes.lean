import StrongColoring.Proof.Words

/-!
# Parallel operations on two-bit colours

A bit in every other position marks a set of terminals. The two bit planes
also permit applying a permutation of the four colours at once. We use the
affine action on two binary coordinates, checking the two direction vectors
for independence.
-/

namespace Proof.Packed

open Kempe

def lanes : ℕ := 0x5555555555

theorem digit_and (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, digit_bit]
  by_cases h : j < 2 <;> simp [h]

theorem digit_or (x y i : ℕ) : digit (x ||| y) i = digit x i ||| digit y i := by
  unfold digit
  rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]

theorem digit_xor (x y i : ℕ) : digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  unfold digit
  rw [Nat.shiftRight_xor_distrib, Nat.and_xor_distrib_right]

theorem digit_lanes {i : ℕ} (hi : i < 20) : digit lanes i = 1 := by
  have h : ∀ j : Fin 20, digit lanes j.val = 1 := by decide +kernel
  exact h ⟨i,hi⟩

theorem digit_fill {i c : ℕ} (hi : i < 20) (hc : c < 4) :
    digit (lanes * c) i = c := by
  have h : ∀ j : Fin 20, ∀ a : Fin 4, digit (lanes * a.val) j.val = a.val := by decide +kernel
  exact h ⟨i,hi⟩ ⟨c,hc⟩

theorem low_one (x i : ℕ) : digit x i &&& 1 = (x.testBit (2*i)).toNat := by
  have h (a : ℕ) : a &&& 1 = (a.testBit 0).toNat := by
    rw [Nat.and_one_is_mod, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one a with he | he <;> simp [he]
  rw [h, digit_bit]
  simp

theorem high_one (x i : ℕ) : digit (x >>> 1) i &&& 1 = (x.testBit (2*i+1)).toNat := by
  rw [low_one, Nat.testBit_shiftRight, Nat.add_comm 1]

theorem two_bits (x i : ℕ) :
    digit x i = (x.testBit (2*i)).toNat + 2 * (x.testBit (2*i+1)).toNat := by
  have h : ∀ a : Fin 4, a.val = (a.val.testBit 0).toNat + 2 * (a.val.testBit 1).toNat := by decide
  have e := h ⟨digit x i, digit_lt x i⟩
  simpa only [digit_bit, Nat.add_zero, show decide (0 < 2) = true by rfl, show decide (1 < 2) = true by rfl, Bool.true_and] using e

theorem lanes_even {i : ℕ} (hi : i < 20) : lanes.testBit (2*i) = true := by
  have h := low_one lanes i
  rw [digit_lanes hi] at h
  exact Bool.toNat_eq_one.mp h.symm

theorem lanes_odd (i : ℕ) : lanes.testBit (2*i+1) = false := by
  by_cases hi : i < 20
  · have h := two_bits lanes i
    rw [digit_lanes hi] at h
    exact Bool.toNat_eq_zero.mp (by omega)
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : lanes < 2^40)
      (Nat.pow_le_pow_right (by decide) (by omega)))

def spread (m c : ℕ) := (m ||| (m <<< 1)) &&& (lanes * c)

theorem spread_digit (m c i : ℕ) (hi : i < 20) (hc : c < 4) :
    digit (spread (m &&& lanes) c) i = if m.testBit (2*i) then c else 0 := by
  let x := m &&& lanes
  have h0 : (x <<< 1).testBit (2*i) = false := by
    rw [Nat.testBit_shiftLeft]
    cases i with
    | zero => rfl
    | succ i =>
      rw [show 2*(i+1)-1 = 2*i+1 by omega, Nat.testBit_and, lanes_odd]
      simp
  have h1 : x.testBit (2*i) = m.testBit (2*i) := by simp [x,Nat.testBit_and,lanes_even hi]
  have e : digit (x ||| (x <<< 1)) i = if m.testBit (2*i) then 3 else 0 := by
    rw [two_bits, Nat.testBit_or, Nat.testBit_or, h0, h1, Nat.testBit_shiftLeft,
      Nat.add_sub_cancel, h1]
    have hx : x.testBit (2*i+1) = false := by simp [x,Nat.testBit_and,lanes_odd]
    rw [hx]
    cases m.testBit (2*i) <;> simp
  rw [spread, digit_and, digit_fill hi hc, e]
  split
  · rw [Nat.and_comm, show (3 : ℕ) = 2^2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hc
  · exact Nat.zero_and _

def paintMask (w c : ℕ) : ℕ :=
  let d := w ^^^ (lanes * c)
  lanes ^^^ ((d ||| (d >>> 1)) &&& lanes)

theorem mask_bit (w c i : ℕ) (hc : c < 4) (hi : i < 20) :
    (paintMask w c).testBit (2*i) = true ↔ digit w i = c := by
  let d := w ^^^ (lanes * c)
  have e : digit d i = 0 ↔ digit w i = c := by
    rw [show digit d i = digit w i ^^^ c from (digit_xor _ _ _).trans
      (by rw [digit_fill hi hc])]
    have ht : ∀ a b : Fin 4, (a.val ^^^ b.val = 0) ↔ a.val = b.val := by decide
    exact ht ⟨_,digit_lt w i⟩ ⟨c,hc⟩
  rw [← e, two_bits]
  change (lanes ^^^ ((d ||| (d >>> 1)) &&& lanes)).testBit (2*i) = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.add_comm 1, lanes_even hi]
  cases d.testBit (2*i) <;> cases d.testBit (2*i+1) <;> decide

def switched (w a b m : ℕ) := w ^^^ spread (m &&& lanes) (a ^^^ b)

theorem switched_digit (w m : ℕ) (a b : Colour) {i : ℕ} (hi : i < 20) :
    digit (switched w a b m) i =
      digit w i ^^^ (if m.testBit (2*i) then (a.val ^^^ b.val) else 0) := by
  have h : ∀ a b : Colour, (a.val ^^^ b.val) < 4 := by decide
  rw [switched, digit_xor, spread_digit _ _ _ hi (h a b)]

/-- The two columns of the linear part, and a translation. -/
def permOK (p : ℕ) : Bool :=
  let a := (p >>> 2) &&& 3
  let b := p >>> 4
  p < 64 && a != 0 && b != 0 && a != b

def palette (p : ℕ) (x : Colour) : Colour :=
  let a := if x.val.testBit 0 then (p >>> 2) &&& 3 else 0
  let b := if x.val.testBit 1 then p >>> 4 else 0
  ⟨((p &&& 3) ^^^ a ^^^ b) % 4, Nat.mod_lt _ (by decide)⟩

theorem palette_injective {p : ℕ} (hp : permOK p = true) : Function.Injective (palette p) := by
  have h : ∀ q : Fin 64, permOK q → ∀ x y, palette q x = palette q y → x = y := by
    decide +kernel
  have hlt : p < 64 := by
    simp only [permOK, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.1.1
  exact fun x y => h ⟨p,hlt⟩ hp x y

def recolour (p w : ℕ) : ℕ :=
  lanes * (p &&& 3) ^^^ spread (w &&& lanes) ((p >>> 2) &&& 3) ^^^
    spread ((w >>> 1) &&& lanes) (p >>> 4)

theorem recolour_digit {p : ℕ} (w i : ℕ) (hp : permOK p = true) (hi : i < 20) :
    atPos (recolour p w) i = palette p (atPos w i) := by
  have hlt : p < 64 := by
    simp only [permOK, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.1.1.1
  have h4 : p >>> 4 < 4 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have e : digit (recolour p w) i =
      (p &&& 3) ^^^ (if w.testBit (2*i) then (p >>> 2) &&& 3 else 0) ^^^
      (if w.testBit (2*i+1) then p >>> 4 else 0) := by
    rw [recolour, digit_xor, digit_xor, digit_fill hi (Nat.lt_succ_of_le Nat.and_le_right),
      spread_digit _ _ _ hi (Nat.lt_succ_of_le Nat.and_le_right), spread_digit _ _ _ hi h4,
      Nat.testBit_shiftRight, Nat.add_comm 1]
  apply Fin.ext
  simp only [atPos, palette, digit_bit, Nat.add_zero, show decide (0 < 2) = true by rfl, show decide (1 < 2) = true by rfl, Bool.true_and]
  rw [← e, Nat.mod_eq_of_lt (digit_lt _ _)]

theorem recolour_list {p : ℕ} (w n : ℕ) (hp : permOK p = true) (hn : n ≤ 20) :
    digits n (recolour p w) = (digits n w).map (palette p) := by
  rw [digits, digits, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact recolour_digit _ _ hp (lt_of_lt_of_le i.isLt hn)

theorem recolour_word {p : ℕ} (s : List ℕ) (w : ℕ) (hp : permOK p = true) (hn : s.sum ≤ 20) :
    unpack s (recolour p w) = draw (palette p) (unpack s w) := by
  apply rings_ext
  · simp
  · rw [draw_flatten, unpack_flatten, unpack_flatten, recolour_list w _ hp hn]

end Proof.Packed
