import StrongColoring.Proof.Planes

/-!
# Matching masks

To verify a row we first check the two ordered lists of positions against
the word. A list must exhaust its colour mask, removing a present bit at
each step. This proves both coverage and absence of repetitions.
-/

namespace Proof.Packed

open Kempe

variable {n : ℕ}

def mark (x : Fin n) := 1 <<< (2*x.val)

def includes (m : ℕ) (x : Fin n) := m.testBit (2*x.val) = true

theorem mark_bit (x y : Fin n) : (mark x).testBit (2*y.val) = decide (x = y) := by
  rw [mark, Nat.one_shiftLeft, Nat.testBit_two_pow]
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

def positions (n : ℕ) : ℕ → ℕ → List (Fin n)
  | 0, _ => []
  | k+1, w =>
    let x := w &&& 31
    if h : x < n then ⟨x,h⟩ :: positions n k (w >>> 5) else []

def matchesMask : List (Fin n) → ℕ → Bool
  | [], m => m == 0
  | i :: t, m => (m &&& mark i != 0) && matchesMask t (m ^^^ mark i)

theorem matchesMask_spec {t : List (Fin n)} {m : ℕ} (h : matchesMask t m = true) :
    t.Nodup ∧ ∀ i : Fin n, i ∈ t ↔ includes m i := by
  induction t generalizing m with
  | nil =>
    rw [matchesMask, beq_iff_eq] at h
    simp [h, includes]
  | cons i t ih =>
    rw [matchesMask, Bool.and_eq_true, bne_iff_ne] at h
    have hi : includes m i := by
      by_contra hn
      apply h.1
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, mark, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases he : 2*i.val = j
      · subst j
        simp [Bool.eq_false_iff.mpr hn]
      · simp [he]
    obtain ⟨hd,hmem⟩ := ih h.2
    have eq (j : Fin n) : j ∈ t ↔ j ≠ i ∧ includes m j := by
      rw [hmem, includes, Nat.testBit_xor, mark_bit]
      by_cases e : j = i
      · subst j
        simp [show m.testBit (2*i.val) = true from hi]
      · simp [Ne.symm e,e,includes]
    refine ⟨List.nodup_cons.mpr ⟨by simp [eq],hd⟩,?_⟩
    intro j
    rw [List.mem_cons,eq]
    by_cases e : j = i
    · subst j; simp [hi]
    · simp [e]

theorem positions_spec {t : List (Fin n)} {w : ℕ} {a : Colour} (hn : n ≤ 20)
    (h : matchesMask t (cut (2*n) (paintMask w a)) = true) :
    t.Nodup ∧ (∀ i, i ∈ t ↔ atPos w i.val = a) ∧
      (classOf (fun i : Fin n => atPos w i.val) a).ncard = t.length := by
  obtain ⟨hd,he⟩ := matchesMask_spec h
  have hmem (i : Fin n) : i ∈ t ↔ atPos w i.val = a := by
    rw [he, includes, cut_bit, decide_eq_true (by omega : 2*i.val < 2*n), Bool.true_and,
      mask_bit _ _ _ a.isLt (by omega)]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  refine ⟨hd,hmem,?_⟩
  have eq : classOf (fun i : Fin n => atPos w i.val) a = ↑t.toFinset :=
    Set.ext fun i => (hmem i).symm.trans List.mem_toFinset.symm
  rw [eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hd]

/-- A mask changes only the two specified classes, and changes both
members of any actual pair together. -/
structure Usable (A B : Set (Fin n)) (f : Fin n → Fin n) (m : ℕ) : Prop where
  only : ∀ i, includes m i → i ∈ A ∨ i ∈ B
  pair : ∀ i ∈ A, includes m i ↔ includes m (f i)

variable {A B : Set (Fin n)} {f : Fin n → Fin n}

theorem usable_zero : Usable A B f 0 := by
  constructor <;> simp [includes]

theorem usable_union {m k : ℕ} (h : Usable A B f m) (g : Usable A B f k) :
    Usable A B f (m ||| k) := by
  have eq (i : Fin n) : includes (m ||| k) i ↔ includes m i ∨ includes k i := by
    simp only [includes, Nat.testBit_or, Bool.or_eq_true]
  exact ⟨fun i hi => ((eq i).mp hi).elim (h.only i) (g.only i),
    fun i hi => (eq i).trans ((or_congr (h.pair i hi) (g.pair i hi)).trans (eq _).symm)⟩

theorem usable_pair (hd : Disjoint A B) (hf : Pairing A B f)
    {x : Fin n} (hx : x ∈ A) : Usable A B f (mark x ||| mark (f x)) := by
  have eq (i : Fin n) : includes (mark x ||| mark (f x)) i ↔ x = i ∨ f x = i := by
    simp only [includes, Nat.testBit_or, mark_bit, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro i hi
    rcases (eq i).mp hi with rfl | rfl
    · exact .inl hx
    · exact .inr (hf.maps hx)
  · intro i hi
    rw [eq,eq]
    have e₁ : f x ≠ i := fun e => Set.disjoint_left.mp hd (e.symm ▸ hi) (hf.maps hx)
    have e₂ : x ≠ f i := fun e => Set.disjoint_left.mp hd (e ▸ hx) (hf.maps hi)
    simp only [e₁,e₂,or_false,false_or]
    exact ⟨congrArg f,hf.inj hx hi⟩

def combine : List ℕ → ℕ → ℕ
  | [], _ => 0
  | m :: t, w =>
    let k := combine t (w >>> 1)
    if w &&& 1 = 0 then k else m ||| k

theorem usable_combine {l : List ℕ} (h : ∀ m ∈ l, Usable A B f m) (k : ℕ) :
    Usable A B f (combine l k) := by
  induction l generalizing k with
  | nil => exact usable_zero
  | cons m t ih =>
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem m hz)) (k >>> 1)
    rw [combine]
    split
    · exact ht
    · exact usable_union (h m List.mem_cons_self) ht

def bundle : List (Fin n) → ℕ
  | [] => 0
  | i :: t => mark i ||| bundle t

theorem usable_bundle (hd : Disjoint A B)
    {t : List (Fin n)} (ht : ∀ j ∈ t, j ∈ B) (hm : ∀ i ∈ A, f i ∉ t) :
    Usable A B f (bundle t) := by
  have eq (i : Fin n) : includes (bundle t) i ↔ i ∈ t := by
    clear ht hm
    induction t with
    | nil => simp [bundle, includes]
    | cons j t ih =>
      change (bundle t).testBit (2*i.val) = true ↔ _ at ih
      simp only [bundle, includes, Nat.testBit_or, mark_bit, Bool.or_eq_true,
        decide_eq_true_eq, ih, List.mem_cons]
      exact or_congr eq_comm Iff.rfl
  refine ⟨fun i hi => .inr (ht i ((eq i).mp hi)),?_⟩
  intro i hi
  rw [eq,eq]
  exact iff_of_false (fun h => Set.disjoint_left.mp hd hi (ht i h)) (hm _ hi)

theorem switched_correct (w m : ℕ) (a b : Colour) (hn : n ≤ 20)
    (h : ∀ i : Fin n, includes m i → atPos w i.val = a ∨ atPos w i.val = b) :
    (fun i : Fin n => atPos (switched w a b m) i.val) =
      changeAt a b {i | includes m i} (fun i => atPos w i.val) := by
  classical
  funext i
  have e := switched_digit w m a b (i := i.val) (by omega)
  by_cases hi : includes m i
  · have ht : m.testBit (2*i.val) = true := hi
    rw [ite_eq_left ht] at e
    rw [changeAt, ite_eq_left (show i ∈ {i | includes m i} from hi)]
    have hh : ∀ x y : Colour, (x.val ^^^ (x.val ^^^ y.val)) = y.val ∧
        (y.val ^^^ (x.val ^^^ y.val)) = x.val := by decide
    rcases h i hi with ha | hb
    · rw [ha, Equiv.swap_apply_left]
      exact Fin.ext (e.trans (by rw [show digit w i = a.val from congrArg Fin.val ha, (hh a b).1]))
    · rw [hb, Equiv.swap_apply_right]
      exact Fin.ext (e.trans (by rw [show digit w i = b.val from congrArg Fin.val hb, (hh a b).2]))
  · rw [changeAt, ite_eq_right (show i ∉ {i | includes m i} from hi)]
    unfold includes at hi
    rw [ite_eq_right hi, Nat.xor_zero] at e
    exact Fin.ext e

end Proof.Packed
