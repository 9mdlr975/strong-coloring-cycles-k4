import StrongColoring.Proof.KempeKernel

/-!
# Certificates for a catalogue of coloured polygons

Each representative stores both readings of the cycle. A lookup supplies
an index, an orientation and a rotation. The check reconstructs the original
word exactly, for every possible input of the given length.
-/

namespace Proof.Packed

open Kempe

structure Atlas where
  count : ℕ
  readings : ℕ → ℕ
  hints : ℕ → ℕ

def Atlas.book (t : Atlas) : Catalogue :=
  ⟨t.count, fun j => t.readings j &&& 65535, fun w => t.hints w >>> 4⟩

def reversed : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w => cut (2*n) (reversed n (w >>> 2)) ||| ((w &&& 3) <<< (2*n))

theorem reversed_digits (n w : ℕ) : digits n (reversed n w) = (digits n w).reverse := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have one : digits 1 (w &&& 3) = [atPos w 0] := digits_cut 1 w
    rw [reversed, digits_join, ih, one, digits_succ, List.reverse_cons]

def turn (n k x : ℕ) : ℕ :=
  cut (2*(n-k)) (x >>> (2*k)) ||| (cut (2*k) x <<< (2*(n-k)))

theorem turn_recode {n k : ℕ} (h : k ≤ n) (x : ℕ) :
    Recode [digits n (turn n k x)] [digits n x] := by
  have e : digits n (turn n k x) = digits (n-k) (x >>> (2*k)) ++ digits k x := by
    unfold turn
    conv => lhs; arg 1; rw [← Nat.sub_add_cancel h]
    rw [digits_join,digits_cut]
  have e' : digits n x = digits k x ++ digits (n-k) (x >>> (2*k)) := by
    conv => lhs; arg 1; rw [← Nat.add_sub_of_le h]
    rw [digits_add]
  rw [e, e']
  exact rotate _ _

def checkReadings (n : ℕ) (t : Atlas) (i : ℕ) : Bool :=
  let w := t.readings i
  w >>> 16 == reversed n (w &&& 65535)

def checkHint (n : ℕ) (t : Atlas) (w : ℕ) : Bool :=
  let h := t.hints w
  let k := h &&& 7
  let r := t.readings (h >>> 4)
  let x := if h &&& 8 = 0 then r &&& 65535 else r >>> 16
  (h >>> 4) < t.count && k ≤ n && turn n k x == w

theorem atlas_sound (n : ℕ) (t : Atlas) (hn : n < 16)
    (hr : Interval (fun j => checkReadings n t j = true) 0 t.count)
    (hh : Interval (fun w => checkHint n t w = true) 0 (2^(2*n))) : Verified n t.book := by
  have parts (w) (hw : w < 2^(2*n)) := hh w (Nat.zero_le _) hw
  constructor
  · exact hn
  · intro w hw
    have he := parts w hw
    simp only [checkHint, Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.1.1
  · intro w hw
    have he := parts w hw
    simp only [checkHint, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
    have hrev := hr _ (Nat.zero_le _) he.1.1
    simp only [checkReadings, beq_iff_eq] at hrev
    conv => lhs; arg 1; arg 2; rw [← he.2]
    apply (turn_recode he.1.2 _).trans
    split
    · exact Recode.refl _
    · rw [hrev,reversed_digits]
      exact (mirror _).symm

end Proof.Packed
