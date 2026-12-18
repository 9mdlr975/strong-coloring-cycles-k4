import StrongColoring.Proof.PathParity
import StrongColoring.Proof.Paths

/-!
# Filling incomplete blocks

An ordinary label has three slots. A label reserved by one vertex of the
base triangle has two slots, both avoiding the reserved colour. Injections
into the slots implement padding by new isolated positions.
-/

namespace Proof.Strands

open SimpleGraph Decomp

variable {A V : Type}

/-- Labels on the left indicate a reserved colour. -/
def capacity : Colour ⊕ A → ℕ
  | .inl _ => 2
  | .inr _ => 3

def pairIndex (x : Colour) (i : Fin 2) : Fin 6 :=
  ⟨2 * x.val + i.val, by omega⟩

def embed : (a : Colour ⊕ A) → Fin (capacity a) → Slot A
  | .inl x, i => .inl (pairIndex x i)
  | .inr a, i => .inr (a,i)

theorem embed_label {a b : Colour ⊕ A} (i : Fin (capacity a)) (j : Fin (capacity b))
    (h : embed a i = embed b j) : a = b := by
  cases a <;> cases b <;> simp only [embed, Sum.inl.injEq, Sum.inr.injEq] at h ⊢ <;>
    try contradiction
  · have e := congrArg Fin.val h
    simp only [pairIndex] at e
    simp only [capacity] at i j
    apply Fin.ext
    omega
  · exact (Prod.mk.inj h).1

private theorem pair_valid : ∀ (j : Fin 8) (x : Colour),
    (∀ i, marked j (pairIndex x i) ≠ x) ∧
    ∀ i k, marked j (pairIndex x i) = marked j (pairIndex x k) → i = k := by
  decide +kernel

theorem embed_inj (a : Colour ⊕ A) (f : A → ℕ) {j : ℕ} (hj : j < 8)
    (i k : Fin (capacity a))
    (h : assign f j (embed a i) = assign f j (embed a k)) : i = k := by
  cases a with
  | inl x => exact (pair_valid ⟨j,hj⟩ x).2 i k h
  | inr x => exact triple_inj (f x) h

theorem path_colours [Fintype V] [Fintype A] {G : SimpleGraph V}
    (p : V → Colour ⊕ A) (s : Set V) (l : List V) (hl : l.Nodup)
    (hm : ∀ v, v ∈ l ↔ v ∈ s) (he : Covers G l s)
    (hp : ∀ a, {v ∈ s | p v = a}.ncard ≤ capacity a) :
    ∃ c : V → Colour,
      (∀ x ∈ s, ∀ y, G.Adj x y → c x ≠ c y) ∧
      (∀ x ∈ s, ∀ y ∈ s, p x = p y → c x = c y → x = y) ∧
      (∀ x ∈ s, ∀ i, p x = .inl i → c x ≠ i) := by
  classical
  let b (a : Colour ⊕ A) := {v ∈ s | p v = a}
  have h (a : Colour ⊕ A) : Nonempty (b a ↪ Fin (capacity a)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]; exact hp a)
  let e (a : Colour ⊕ A) := Classical.choice (h a)
  let slot := fun x => if hx : x ∈ s then embed (p x) (e (p x) ⟨x, hx, rfl⟩) else .inl 0
  have es (a) (x : V) (hx : x ∈ s) (he : p x = a) :
      slot x = embed a (e a ⟨x,hx,he⟩) := by
    subst a
    simp [slot, hx]
  have ea (f : A → ℕ) (j : ℕ) (hj : j < 8) (x : V) (hx : x ∈ s) (y : V) (hy : y ∈ s)
      (h : p x = p y) (hc : assign f j (slot x) = assign f j (slot y)) : x = y := by
    rw [es _ x hx h, es _ y hy rfl] at hc
    exact congrArg Subtype.val ((e (p y)).injective (embed_inj (p y) f hj _ _ hc))
  have hn : (l.map slot).Nodup := by
    refine hl.map_on ?_
    intro x hx y hy he
    replace hx := (hm x).mp hx
    replace hy := (hm y).mp hy
    apply ea (fun _ => 0) 0 (by decide) x hx y hy _ (congrArg _ he)
    rw [es _ x hx rfl, es _ y hy rfl] at he
    exact embed_label _ _ he
  obtain ⟨f,j,hj,hc⟩ := colour_slots _ hn
  refine ⟨assign f j ∘ slot, ?_, ea f j hj, ?_⟩
  · have hchain := (List.isChain_map _).mp hc
    intro x hx y hxy
    rcases he x hx y hxy with e | e
    · exact (List.isChain_pair (R := fun a b => assign f j (slot a) ≠ assign f j (slot b))).mp (hchain.infix e)
    · exact Ne.symm ((List.isChain_pair (R := fun a b => assign f j (slot a) ≠ assign f j (slot b))).mp (hchain.infix e))
  · intro x hx i hi
    rw [Function.comp_apply, es _ x hx hi]
    exact (pair_valid ⟨j,hj⟩ i).1 _

end Proof.Strands
