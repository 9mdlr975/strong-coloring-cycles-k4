import StrongColoring.Proof.SwitchTree
import StrongColoring.Proof.Orbit

/-!
# Checking a topologically ordered Kempe strategy

An initial row already satisfies every cyclic inequality. A subsequent
row specifies one colour pair and a tree of responses. Every response
must lead to a strictly earlier row after certified symmetries. The
well-founded order is on the individual rows, not on batches of rows.
-/

namespace Proof.Packed

open Kempe

/-- An interval of a verification, with inclusive lower and exclusive upper bound. -/
def Interval (P : ℕ → Prop) (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → P i

theorem Interval.join {P : ℕ → Prop} {a b c : ℕ} (h : Interval P a b) (k : Interval P b c) :
    Interval P a c := by
  intro i ha hc
  exact (lt_or_ge i b).elim (h i ha) (fun hb => k i hb hc)

def checkRange (test : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => test (lo+k) && checkRange test lo k

theorem checkRange_sound {test : ℕ → Bool} {lo len : ℕ}
    (h : checkRange test lo len = true) : Interval (fun i => test i = true) lo (lo+len) := by
  induction len with
  | zero => intro i hi he; omega
  | succ k ih =>
    rw [checkRange, Bool.and_eq_true] at h
    intro i hi he
    rcases lt_or_eq_of_le (show i ≤ lo+k by omega) with hlt | rfl
    · exact ih h.2 i hi hlt
    · exact h.1

structure Table where
  size : ℕ
  get : ℕ → ℕ

def Clear (s : List ℕ) (t : Table) : Prop :=
  ∀ i, i < t.size → ¬ThreatAt s (t.get i)

def Descends (s : List ℕ) (t : Table) (i : ℕ) : Prop :=
  ThreatAt s (t.get i) → ∃ j, j < i ∧ ThreatAt s (t.get j)

def cyclicOK : List Colour → Bool
  | [] => true
  | x :: t => decide ((x :: t ++ [x]).IsChain (· ≠ ·))

def baseRow (s : List ℕ) (t : Table) (i : ℕ) : Bool :=
  (unpack s (t.get i)).all cyclicOK

theorem baseRows {s : List ℕ} {t : Table} {k : ℕ}
    (h : checkRange (baseRow s t) 0 k = true) : Interval (Descends s t) 0 k := by
  intro i lo hi hw
  have he := checkRange_sound h i lo (by omega)
  apply False.elim
  apply Obstruction.bad hw
  intro u hu
  have he' := List.all_eq_true.mp he u hu
  cases u with
  | nil => trivial
  | cons => rw [cyclicOK, decide_eq_true_eq] at he'; exact he'

/-- Low thirteen bits are the rank, the next six encode the affine palette. -/
def destination (lib : Library) (s : List ℕ) (t : Table) (i w ref : ℕ) : Bool :=
  let j := ref &&& 8191
  j < i && sameOrbit lib s w (t.get j) (ref >>> 13)

/-- A record contains two colour indices, two lengths, ten five-bit positions,
a sixteen-bit offset in the local stream and a six-bit leaf count. -/
def checkRows (lib : Library) (s : List ℕ) (t : Table) (lo records stream : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let i := lo+k
    let record := field records (82*k) 82
    let leaves := record >>> 76
    let offset := (record >>> 60) &&& 65535
    if strategy s.sum (t.get i) (destination lib s t i) record (stream >>> offset) leaves
    then checkRows lib s t lo records stream k + leaves else 1000000

theorem rows_sound {lib : Library} {s : List ℕ} {t : Table} {lo len records stream : ℕ}
    (hl : Sound lib s) (hn : s.sum ≤ 20)
    (h : checkRows lib s t lo records stream len < 1000000) :
    Interval (Descends s t) lo (lo+len) := by
  induction len with
  | zero => intro i hi he; omega
  | succ k ih =>
    rw [checkRows] at h
    split at h
    · rename_i hs
      intro i hle hlt hw
      rcases lt_or_eq_of_le (show i ≤ lo+k by omega) with e | rfl
      · exact ih (by omega) i hle e hw
      obtain ⟨w,ref,he,hd⟩ := strategy_sound _ _ _ _ _ hs hw
      rw [destination,Bool.and_eq_true,decide_eq_true_eq] at hd
      exact ⟨_,hd.1,return_to_row hl hn hd.2 he⟩
    · omega

theorem SoundnessAndEvaluator {s : List ℕ} {t : Table}
    (h : Interval (Descends s t) 0 t.size) : Clear s t := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hw
    obtain ⟨j,hj,he⟩ := h i (Nat.zero_le i) hi hw
    exact ih j hj (hj.trans hi) he

end Proof.Packed
