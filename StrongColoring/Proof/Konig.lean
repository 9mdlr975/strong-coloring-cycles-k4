import StrongColoring.Proof.Helpers

/-!
# König's line-colouring theorem with labelled parallel edges

The two endpoint maps need not separate the edges. Direct one colour from
right to left and the other from left to right. Every node has at most one
predecessor and at most one successor, so the forward set of any source
is closed under both directions. This also gives independent switches at
terminal leaves.
-/

namespace Proof.Konig

open Relation

variable {L R E K : Type} {l : E → L} {r : E → R} {s : Set E} {c : E → K}

/-- Equal-coloured edges at a common endpoint are identical. -/
def Proper (l : E → L) (r : E → R) (s : Set E) (c : E → K) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, l x = l y ∨ r x = r y → c x = c y → x = y

def Arc (l : E → L) (r : E → R) (s : Set E) (c : E → K) (a b : K) :
    L ⊕ R → L ⊕ R → Prop
  | .inr u, .inl v => ∃ x ∈ s, r x = u ∧ l x = v ∧ c x = a
  | .inl u, .inr v => ∃ x ∈ s, l x = u ∧ r x = v ∧ c x = b
  | _, _ => False

def Source {A : Type} (d : A → A → Prop) (x : A) : Prop := ∀ y, ¬d y x

def Closed {A : Type} (d : A → A → Prop) (P : A → Prop) : Prop :=
  ∀ ⦃x y⦄, d x y → (P x ↔ P y)

theorem predecessor (h : Proper l r s c) {a b : K} {x y z : L ⊕ R}
    (hx : Arc l r s c a b x z) (hy : Arc l r s c a b y z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp only [Arc] at hx hy <;> try contradiction
  · obtain ⟨i, hi, rfl, rfl, ei⟩ := hx
    obtain ⟨j, hj, rfl, he, ej⟩ := hy
    rw [h i hi j hj (.inr he.symm) (ei.trans ej.symm)]
  · obtain ⟨i, hi, rfl, rfl, ei⟩ := hx
    obtain ⟨j, hj, rfl, he, ej⟩ := hy
    rw [h i hi j hj (.inl he.symm) (ei.trans ej.symm)]

theorem arc_reverse {a b : K} {x y : L ⊕ R} :
    Arc l r s c a b x y ↔ Arc l r s c b a y x := by
  cases x <;> cases y <;> simp [Arc, and_left_comm]

theorem forward_closed (h : Proper l r s c) {a b : K} {u : L ⊕ R}
    (hs : Source (Arc l r s c a b) u) :
    Closed (Arc l r s c a b) (ReflTransGen (Arc l r s c a b) u) := by
  intro x y e
  refine ⟨fun hx => hx.tail e, fun hy => ?_⟩
  rcases hy.cases_tail with rfl | ⟨z, hz, ez⟩
  · exact (hs _ e).elim
  · rwa [predecessor h e ez]

theorem forward_source {A : Type} {d : A → A → Prop} {u v : A}
    (hs : Source d v) (h : ReflTransGen d u v) : u = v := by
  rcases h.cases_tail with rfl | ⟨z, _, e⟩
  · rfl
  · exact (hs z e).elim

variable [DecidableEq K]

open Classical in
noncomputable def switch (l : E → L) (c : E → K) (a b : K) (P : L ⊕ R → Prop) (x : E) : K :=
  if P (.inl (l x)) then Equiv.swap a b (c x) else c x

open Classical in
theorem switch_right {a b : K} {P : L ⊕ R → Prop} (hp : Closed (Arc l r s c a b) P)
    {x : E} (hx : x ∈ s) :
    switch l c a b P x = if P (.inr (r x)) then Equiv.swap a b (c x) else c x := by
  unfold switch
  by_cases ha : c x = a
  · have e : Arc l r s c a b (.inr (r x)) (.inl (l x)) := ⟨x, hx, rfl, rfl, ha⟩
    simp only [← hp e]
  by_cases hb : c x = b
  · have e : Arc l r s c a b (.inl (l x)) (.inr (r x)) := ⟨x, hx, rfl, rfl, hb⟩
    simp only [hp e]
  simp [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem switched (h : Proper l r s c) {a b : K} {P : L ⊕ R → Prop}
    (hp : Closed (Arc l r s c a b) P) : Proper l r s (switch l c a b P) := by
  classical
  intro x hx y hy he hc
  apply h x hx y hy he
  rcases he with he | he
  · unfold switch at hc
    rw [he] at hc
    split at hc
    · exact (Equiv.swap a b).injective hc
    · exact hc
  · rw [switch_right hp hx, switch_right hp hy, he] at hc
    split at hc
    · exact (Equiv.swap a b).injective hc
    · exact hc

private theorem missing [Finite E] {k : ℕ} (l : E → L) (hl : ∀ u, {x | l x = u}.ncard ≤ k)
    (c : E → Fin k) {x : E} (hx : x ∉ s) : ∃ a, ∀ y ∈ s, l y = l x → c y ≠ a := by
  let t := {y ∈ s | l y = l x}
  have hlt : t.ncard < k := lt_of_lt_of_le (Set.ncard_lt_ncard
    (show t ⊂ {y | l y = l x} from ⟨fun _ h => h.2, fun h => hx (h (a := x) rfl).1⟩)) (hl _)
  by_contra! hn
  have he : c '' t = Set.univ := by
    refine Set.eq_univ_of_forall ?_
    intro a
    obtain ⟨y, hy, he, rfl⟩ := hn a
    exact ⟨y, ⟨hy, he⟩, rfl⟩
  have hle : (c '' t).ncard ≤ t.ncard := Set.ncard_image_le
  rw [he, Set.ncard_univ, Nat.card_fin] at hle
  omega

private theorem extend [Finite E] {k : ℕ} (hl : ∀ u, {x | l x = u}.ncard ≤ k)
    (hr : ∀ v, {x | r x = v}.ncard ≤ k) {c : E → Fin k} (h : Proper l r s c)
    {x : E} (hx : x ∉ s) : ∃ d : E → Fin k, Proper l r (insert x s) d := by
  classical
  obtain ⟨a, ha⟩ := missing l hl c hx
  obtain ⟨b, hb⟩ := missing r hr c hx
  let D := Arc l r s c a b
  have hL : Source D (.inl (l x)) := by
    rintro (u | v) e
    · exact e
    obtain ⟨y, hy, _, ey, he⟩ := e
    exact ha y hy ey he
  have hR : Source D (.inr (r x)) := by
    rintro (u | v) e
    · obtain ⟨y, hy, _, ey, he⟩ := e
      exact hb y hy ey he
    · exact e
  let P := ReflTransGen D (.inr (r x))
  have hp : Closed D P := forward_closed h hR
  have hn : ¬P (.inl (l x)) := by intro hu; cases forward_source hL hu
  let d := switch l c a b P
  have hd : Proper l r s d := switched h hp
  have he : ∀ y ∈ s, l y = l x ∨ r y = r x → d y ≠ a := by
    rintro y hy (e | e)
    · simpa [d, switch, e, hn] using ha y hy e
    · unfold d
      rw [switch_right hp hy, e, ite_eq_left (show P (.inr (r x)) from .refl)]
      exact fun h' => hb y hy e ((Equiv.swap a b).injective
        (h'.trans (Equiv.swap_apply_right a b).symm))
  let f := fun y => if y = x then a else d y
  have hf (y : E) (hy : y ∈ s) : f y = d y :=
    ite_eq_right (fun e : y = x => hx (e ▸ hy))
  have hfx : f x = a := ite_eq_left rfl
  refine ⟨f, ?_⟩
  rintro u (rfl | hu) v (rfl | hv) e eq
  · rfl
  · rw [hfx, hf _ hv] at eq
    exact (he v hv (e.imp Eq.symm Eq.symm) eq.symm).elim
  · rw [hfx, hf _ hu] at eq
    exact (he u hu e eq).elim
  · rw [hf _ hu, hf _ hv] at eq
    exact hd _ hu _ hv e eq

theorem colour [Fintype E] (k : ℕ) (l : E → L) (r : E → R)
    (hl : ∀ u, {x | l x = u}.ncard ≤ k) (hr : ∀ v, {x | r x = v}.ncard ≤ k) :
    ∃ c : E → Fin k, Proper l r Set.univ c := by
  classical
  cases isEmpty_or_nonempty E with
  | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x⟩
  | inr h =>
    obtain ⟨x⟩ := h
    have hk : 0 < k := lt_of_lt_of_le ((Set.ncard_pos (Set.toFinite _)).mpr
      (show {y | l y = l x}.Nonempty from ⟨x, rfl⟩)) (hl (l x))
    rw [← Finset.coe_univ]
    generalize (Finset.univ : Finset E) = t
    induction t using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hk⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | insert y t hy ih =>
      obtain ⟨c, hc⟩ := ih
      rw [Finset.coe_insert]
      exact extend hl hr hc hy

theorem BipartiteMultigraphEdgeColoring (k : ℕ) (L R E : Type)
    [Fintype L] [Fintype R] [Fintype E] (left : E → L) (right : E → R)
    (hl : ∀ u, {x | left x = u}.ncard ≤ k) (hr : ∀ v, {x | right x = v}.ncard ≤ k) :
    ∃ c : E → Fin k, ∀ x y, x ≠ y → (left x = left y ∨ right x = right y) → c x ≠ c y := by
  obtain ⟨c, h⟩ := colour k left right hl hr
  exact ⟨c, fun x y hn e he => hn (h x trivial y trivial e he)⟩

end Proof.Konig
