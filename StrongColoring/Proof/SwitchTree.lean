import StrongColoring.Proof.MaskPairs

/-!
# A universal tree of partial injections

A node consumes the next position of the smaller class. Its children
enumerate every remaining partner. A nonzero five-bit selector may close
a branch immediately, using only pairs fixed so far. Once all pairs are
fixed, the remaining singletons can be switched as one additional group.
A successful traversal returns the unused bits and the number of leaves.
-/

namespace Proof.Packed

open Kempe

abbrev Cursor := ℕ × ℕ

def visit {α : Type} (check : α → Cursor → Option Cursor) :
    List α → Cursor → Option Cursor
  | [], cur => some cur
  | x :: t, cur =>
    match check x cur with
    | none => none
    | some next => visit check t next

theorem visit_sound {α : Type} {check : α → Cursor → Option Cursor}
    {l : List α} {p q : Cursor} (h : visit check l p = some q) :
    ∀ x ∈ l, ∃ i j, check x i = some j := by
  induction l generalizing p with
  | nil => simp
  | cons x l ih =>
    rw [visit] at h
    cases he : check x p with
    | none => simp [he] at h
    | some k =>
      rw [he] at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨p,k,he⟩
      · exact ih (p := k) h y hy

/-- The nineteen-bit reference following a selector identifies the target
row and the palette change. -/
def leaf (win : ℕ → ℕ → Bool) (moves : List ℕ) (cur : Cursor) : Option Cursor :=
  if win (combine moves (cur.1 &&& 31)) ((cur.1 >>> 5) &&& 0x7ffff)
  then some (cur.1 >>> 24, cur.2 + 1) else none

variable {n : ℕ}

def explore (win : ℕ → ℕ → Bool) :
    List (Fin n) → List (Fin n) → List ℕ → Cursor → Option Cursor
  | [], ys, moves, cur => leaf win (bundle ys :: moves) cur
  | x :: xs, ys, moves, cur =>
    visit (fun y p =>
      let more := (mark x ||| mark y) :: moves
      if p.1 &&& 31 = 0 then explore win xs (ys.erase y) more (p.1 >>> 5, p.2)
      else leaf win more p) ys cur

variable {A B : Set (Fin n)} {f : Fin n → Fin n} {win : ℕ → ℕ → Bool}

private theorem leaf_sound {l : List ℕ} {p q : Cursor}
    (h : leaf win l p = some q) (hs : ∀ m ∈ l, Usable A B f m) :
    ∃ m i, Usable A B f m ∧ win m i = true := by
  unfold leaf at h
  split at h
  · exact ⟨_,_,usable_combine hs _,by assumption⟩
  · contradiction

/-- Follow the actual pairing down the tree. The invariant records that
among the original domain positions exactly the remaining ones have
partners still in the list. -/
theorem explore_sound (hd : Disjoint A B) (hf : Pairing A B f)
    {xs ys : List (Fin n)} {moves : List ℕ} {p q : Cursor}
    (h : explore win xs ys moves p = some q)
    (hx : xs.Nodup) (hy : ys.Nodup) (ha : ∀ i ∈ xs, i ∈ A) (hb : ∀ i ∈ ys, i ∈ B)
    (hr : ∀ i ∈ A, i ∈ xs ↔ f i ∈ ys) (hm : ∀ m ∈ moves, Usable A B f m) :
    ∃ m i, Usable A B f m ∧ win m i = true := by
  induction xs generalizing ys moves p q with
  | nil =>
    rw [explore] at h
    apply leaf_sound h
    intro m he
    rcases List.mem_cons.mp he with rfl | he
    · exact usable_bundle hd hb (fun i hi he => List.not_mem_nil ((hr i hi).mpr he))
    · exact hm m he
  | cons x xs ih =>
    have hxa := ha x List.mem_cons_self
    have hxy := (hr x hxa).mp List.mem_cons_self
    rw [explore] at h
    obtain ⟨i,j,he⟩ := visit_sound h _ hxy
    have hm' : ∀ m ∈ (mark x ||| mark (f x)) :: moves, Usable A B f m := by
      intro m h'
      rcases List.mem_cons.mp h' with rfl | h'
      · exact usable_pair hd hf hxa
      · exact hm _ h'
    dsimp only at he
    split at he
    · obtain ⟨hn,hx⟩ := List.nodup_cons.mp hx
      refine ih he hx (hy.erase _) (fun k hk => ha k (List.mem_cons_of_mem _ hk))
        (fun k hk => hb k (List.mem_of_mem_erase hk)) ?_ hm'
      intro z hz
      rw [hy.mem_erase_iff, ← hr z hz, List.mem_cons]
      by_cases hzx : z = x
      · subst z; simp [hn]
      · simp [hzx, show f z ≠ f x from fun h => hzx (hf.inj hz hxa h)]
    · exact leaf_sound he hm'

/-- Order and size checks followed by the full adversarial search.
The two position fields have five bits per index and at most five indices. -/
def strategy (n w : ℕ) (win : ℕ → ℕ → Bool) (row stream : ℕ) (leaves : ℕ) : Bool :=
  let a := row &&& 3
  let b := (row >>> 2) &&& 3
  let x := positions n ((row >>> 4) &&& 7) (row >>> 10)
  let y := positions n ((row >>> 7) &&& 7) (row >>> 35)
  n ≤ 20 && a != b && x.length ≤ y.length &&
    matchesMask x (cut (2*n) (paintMask w a)) &&
    matchesMask y (cut (2*n) (paintMask w b)) &&
    match explore (fun m => win (switched w a b m)) x y [] (stream,0) with
    | none => false
    | some z => z.2 == leaves

theorem strategy_sound (s : List ℕ) (w row stream leaves : ℕ)
    (h : strategy s.sum w win row stream leaves = true)
    (hw : ThreatAt s w) :
    ∃ y i, ThreatAt s y ∧ win y i = true := by
  let a := atPos row 0
  let b := atPos row 1
  let xs := positions s.sum ((row >>> 4) &&& 7) (row >>> 10)
  let ys := positions s.sum ((row >>> 7) &&& 7) (row >>> 35)
  let c := fun i : Fin s.sum => atPos w i.val
  change (decide (s.sum ≤ 20) && (a.val != b.val) && decide (xs.length ≤ ys.length) &&
    matchesMask xs (cut (2*s.sum) (paintMask w a.val)) &&
    matchesMask ys (cut (2*s.sum) (paintMask w b.val)) &&
    (match explore (fun m => win (switched w a b m)) xs ys [] (stream,0) with
    | none => false
    | some z => z.2 == leaves)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨hn,hne⟩,hle⟩,hx⟩,hy⟩,he⟩ := h
  obtain ⟨hdx,hmx,hcx⟩ := positions_spec (a := a) hn hx
  obtain ⟨hdy,hmy,hcy⟩ := positions_spec (a := b) hn hy
  have hab : a ≠ b := fun e => hne (congrArg Fin.val e)
  have hd : Disjoint (classOf c a) (classOf c b) :=
    Set.disjoint_left.mpr (fun _ h k => hab (Eq.trans (Eq.symm h) k))
  obtain ⟨f,hf,hs⟩ := threat_switches s c ((threat_iff s w).mp hw) a b hab (by
    rw [hcx,hcy]; exact hle)
  cases et : explore (fun m => win (switched w a b m)) xs ys [] (stream,0) with
  | none => simp [et] at he
  | some q =>
    obtain ⟨m,i,hm,hwin⟩ := explore_sound hd hf et hdx hdy
      (fun j => (hmx j).mp) (fun j => (hmy j).mp)
      (fun j hj => iff_of_true ((hmx j).mpr hj) ((hmy _).mpr (hf.maps hj))) (by simp)
    refine ⟨_,i,?_,hwin⟩
    rw [threat_iff, switched_correct w m a b hn hm.only]
    exact hs _ hm.pair

end Proof.Packed
