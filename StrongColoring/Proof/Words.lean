import StrongColoring.Proof.BoundaryGame

/-!
# Packed boundary words

Digits are base four, in terminal order, least significant first. A shape
specifies the successive cycle lengths. Bits beyond the last digit do not
affect the represented word.
-/

namespace Proof.Packed

open Kempe

def cut (k w : ℕ) := w &&& ((1 <<< k) - 1)
def field (w lo width : ℕ) := cut width (w >>> lo)
def digit (w i : ℕ) := (w >>> (2*i)) &&& 3

theorem cut_mod (k w : ℕ) : cut k w = w % (2^k) := by
  rw [cut, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem cut_lt (k w : ℕ) : cut k w < 2^k := by
  rw [cut_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem field_lt (w lo k : ℕ) : field w lo k < 2^k := cut_lt _ _

theorem digit_lt (w i : ℕ) : digit w i < 4 := Nat.lt_succ_of_le Nat.and_le_right

def atPos (w i : ℕ) : Colour := ⟨digit w i, digit_lt _ _⟩

def digits (n w : ℕ) := List.ofFn fun i : Fin n => atPos w i

def unpack : List ℕ → ℕ → Rings Colour
  | [], _ => []
  | k :: s, w => digits k w :: unpack s (w >>> (2*k))

def pack : List Colour → ℕ
  | [] => 0
  | c :: t => c.val + 4 * pack t

theorem shift_twice (w i j : ℕ) : w >>> i >>> j = w >>> (i+j) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, Nat.pow_add]

theorem digit_shift (w i j : ℕ) : digit (w >>> (2*i)) j = digit w (i+j) := by
  rw [digit, digit, shift_twice, Nat.mul_add]

theorem digit_bit (w i j : ℕ) : (digit w i).testBit j =
    (decide (j < 2) && w.testBit (2*i+j)) := by
  change (cut 2 (w >>> (2*i))).testBit j = _
  rw [cut_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem cut_bit (w k i : ℕ) : (cut k w).testBit i = (decide (i<k) && w.testBit i) := by
  rw [cut_mod, Nat.testBit_mod_two_pow]

theorem digit_cut {i n : ℕ} (hi : i < n) (w : ℕ) : digit (cut (2*n) w) i = digit w i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit, digit_bit, cut_bit]
  by_cases hj : j < 2
  · simp [hj, show 2*i+j < 2*n by omega]
  · simp [hj]

theorem digits_add (m n w : ℕ) :
    digits (m+n) w = digits m w ++ digits n (w >>> (2*m)) := by
  rw [digits, List.ofFn_add]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply Fin.ext
  exact (digit_shift w m i).symm

theorem digits_cut (n w : ℕ) : digits n (cut (2*n) w) = digits n w := by
  apply congrArg List.ofFn
  funext i
  exact Fin.ext (digit_cut i.isLt _)

theorem digits_join (m n u v : ℕ) :
    digits (m+n) (cut (2*m) u ||| (v <<< (2*m))) = digits m u ++ digits n v := by
  rw [digits_add]
  have h : cut (2*m) (cut (2*m) u ||| (v <<< (2*m))) = cut (2*m) u := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [cut_bit, Nat.testBit_or, cut_bit, Nat.testBit_shiftLeft]
    by_cases hi : i < 2*m <;> simp [hi, Nat.not_le.mpr, show (i ≥ 2*m) ↔ ¬i < 2*m from not_lt.symm]
  have h' : (cut (2*m) u ||| (v <<< (2*m))) >>> (2*m) = v := by
    rw [Nat.shiftRight_or_distrib, Nat.shiftRight_eq_zero _ _ (cut_lt _ _), Nat.zero_or]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left,
      Nat.le_add_right, decide_true, Bool.true_and]
  rw [h', ← digits_cut m (cut _ u ||| _), h, digits_cut]

@[simp] theorem digits_length (n w : ℕ) : (digits n w).length = n := List.length_ofFn

theorem digits_succ (n w : ℕ) :
    digits (n+1) w = atPos w 0 :: digits n (w >>> 2) := by
  rw [Nat.add_comm n, digits_add]
  rfl

theorem pack_lt (l : List Colour) : pack l < 2^(2*l.length) := by
  induction l with
  | nil => decide
  | cons c t ih =>
    have hc : c.val < 4 := c.isLt
    rw [pack, List.length_cons, Nat.mul_add, Nat.pow_add]
    omega

theorem unpack_digits (l : List Colour) : digits l.length (pack l) = l := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    have hc : c.val < 4 := c.isLt
    rw [List.length_cons, digits_succ, pack]
    have e : atPos (c.val + 4*pack t) 0 = c := by
      apply Fin.ext
      change cut 2 (c.val + 4*pack t) = c.val
      rw [cut_mod]
      omega
    have h : (c.val + 4*pack t) >>> 2 = pack t := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [e,h,ih]

@[simp] theorem unpack_shape (s : List ℕ) (w : ℕ) : shape (unpack s w) = s := by
  induction s generalizing w with
  | nil => rfl
  | cons k t ih =>
    change (digits k w).length :: shape (unpack t (w >>> (2*k))) = _
    rw [digits_length, ih]

@[simp] theorem unpack_flatten (s : List ℕ) (w : ℕ) :
    (unpack s w).flatten = digits s.sum w := by
  induction s generalizing w with
  | nil => rfl
  | cons k t ih => rw [unpack, List.flatten_cons, ih, List.sum_cons, digits_add]

theorem unpack_pack {s : List ℕ} {w : Rings Colour} (h : shape w = s) :
    unpack s (pack w.flatten) = w := by
  refine rings_ext ((unpack_shape _ _).trans h.symm) ?_
  rw [unpack_flatten, show s.sum = w.flatten.length by rw [List.length_flatten, ← h]; rfl,
    unpack_digits]

theorem unpack_join (s t : List ℕ) (u v : ℕ) :
    unpack (s ++ t) (cut (2*s.sum) u ||| (v <<< (2*s.sum))) =
      unpack s u ++ unpack t v := by
  apply rings_ext
  · rw [unpack_shape]
    have ha {A : Type} (x y : Rings A) : shape (x ++ y) = shape x ++ shape y :=
      List.map_append
    rw [ha, unpack_shape, unpack_shape]
  · rw [unpack_flatten, List.sum_append, digits_join, List.flatten_append,
      unpack_flatten, unpack_flatten]

def ThreatAt (s : List ℕ) (w : ℕ) : Prop := Obstruction (unpack s w)

theorem threat_iff (s : List ℕ) (w : ℕ) :
    ThreatAt s w ↔ Threat s (fun i => atPos w i) := by
  refine ⟨fun h => ⟨_,h,unpack_shape _ _,unpack_flatten _ _⟩, ?_⟩
  rintro ⟨y,h,hs,he⟩
  have e : y = unpack s w :=
    rings_ext (hs.trans (unpack_shape _ _).symm) (he.trans (unpack_flatten _ _).symm)
  unfold ThreatAt
  rwa [← e]

end Proof.Packed
