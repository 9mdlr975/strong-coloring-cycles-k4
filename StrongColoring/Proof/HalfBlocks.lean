import StrongColoring.Proof.Sponsors

/-!
# Selecting half of each four-block

Pair the four positions inside each block. The second part of the alternating
order cannot contain a whole pair. The first part therefore contains at least
two vertices of every block and its induced base graph is a matching.
-/

namespace Proof.ElementaryIT

open SimpleGraph Spec

variable {V : Type} {G : SimpleGraph V}

def Sparse (G : SimpleGraph V) (s : Set V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, G.Adj x y → G.Adj x z → y = z

variable [Fintype V] [DecidableRel G.Adj]

private theorem sparse_of_guard (hd : ∀ v, G.degree v ≤ 2)
    {d : Arrows V} (he : ∀ x y, d.edge x y → G.Adj x y)
    (hs : ∀ y, G.degree y = 2 → ∃ x, d.edge x y)
    {a b : Set V} (hab : Disjoint a b) (ha : Guard d a b) :
    Sparse G a := by
  intro x hx y hy z hz ey ez
  by_contra hne
  have two : (G.neighborSet x).ncard ≤ 2 := by rw [neighbor_ncard]; exact hd x
  have deg : G.degree x = 2 := by
    have h : ({y,z} : Set V) ⊆ G.neighborSet x := Set.insert_subset ey
      (Set.singleton_subset_iff.mpr ez)
    have hle := Set.ncard_le_ncard h
    rw [Set.ncard_pair hne, neighbor_ncard] at hle
    exact le_antisymm (hd x) hle
  have all (v : V) (hv : G.Adj x v) : v ∈ a := by
    rcases two_neighbors two ey ez hne hv with rfl | rfl <;> assumption
  obtain ⟨u,e⟩ := hs _ deg
  obtain ⟨v,hv,h⟩ := ha u (all _ (he _ _ e).symm) x hx e
  exact Set.disjoint_left.mp hab
    (all _ (h.elim (he x v) (fun k => (he v x k).symm))) hv

def half (i : Fin 4) : Fin 2 := ⟨i.val / 2, by omega⟩

private theorem half_unique : ∀ i j k : Fin 4,
    i ≠ j → i ≠ k → half i = half j → half i = half k → j = k := by decide

private theorem block_arrows (p : V → V) (hp : IsFourBlockPartition p) :
    ∃ e : Arrows V, ∀ a b : Set V, a ∪ b = Set.univ → Disjoint a b → Guard e b a →
      ∀ v, 2 ≤ {x ∈ a | p x = p v}.ncard := by
  obtain ⟨i, hi⟩ := fibre_slots p (fibre_le_of_occupied p (k := 4) (fun v => (hp v).le))
  let e : Arrows V :=
    { edge := fun x y => x ≠ y ∧ p x = p y ∧ half (i x) = half (i y)
      irreflexive := fun _ h => h.1 rfl
      unique := by
        rintro x y z ⟨hxy,py,iy⟩ ⟨hxz,pz,iz⟩
        exact hi y z (py.symm.trans pz) (half_unique _ _ _
          (fun e => hxy (hi x y py e)) (fun e => hxz (hi x z pz e)) iy iz) }
  refine ⟨e, ?_⟩
  intro a b hu hab hb v
  let s := {x ∈ b | p x = p v}
  let t := {x ∈ a | p x = p v}
  have hle : s.ncard ≤ (Set.univ : Set (Fin 2)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun x => half (i x)) (fun _ _ => Set.mem_univ _) ?_
    intro x hx y hy eq
    by_contra hxy
    have he : e.edge x y := ⟨hxy, hx.2.trans hy.2.symm, eq⟩
    have he' : e.edge y x := ⟨Ne.symm hxy, he.2.1.symm, eq.symm⟩
    obtain ⟨z,hz,hz'⟩ := hb x hx.1 y hy.1 he
    have h : e.edge y z := hz'.elim id (fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩)
    have hzx := e.unique _ _ _ h he'
    exact Set.disjoint_left.mp hab (hzx ▸ hz) hx.1
  rw [Set.ncard_univ, Nat.card_fin] at hle
  have h : t ∪ s = {x | p x = p v} := by
    ext x
    have hx : x ∈ a ∨ x ∈ b := show x ∈ a ∪ b by rw [hu]; trivial
    simp only [t, s, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have he := hp v
  rw [← h, Set.ncard_union_eq (show Disjoint t s from Set.disjoint_left.mpr
    (fun _ hx hy => Set.disjoint_left.mp hab hx.1 hy.1))] at he
  change 2 ≤ t.ncard
  omega

theorem half_blocks (hd : ∀ v, G.degree v ≤ 2) (p : V → V)
    (hp : IsFourBlockPartition p) :
    ∃ a : Set V, Sparse G a ∧ ∀ v, 2 ≤ {x ∈ a | p x = p v}.ncard := by
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨∅, fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  | inr h =>
    obtain ⟨d,he,hs⟩ := base_arrows hd
    obtain ⟨e,he'⟩ := block_arrows p hp
    obtain ⟨x⟩ := h
    obtain ⟨a,b,_,hu,hab,ha,hb⟩ := alternate d e Set.univ x trivial
    exact ⟨a, sparse_of_guard hd he hs hab ha, he' a b hu hab hb⟩

end Proof.ElementaryIT
