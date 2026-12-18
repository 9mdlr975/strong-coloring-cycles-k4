import StrongColoring.Proof.LongCycles

/-!
# The inside incidence problem

The vertices in the touched blocks are edge identifiers, so a repeated
block-cycle incidence is retained. On the right, all ports form a single
node, a triangle or a square gives one node, and each position on a
longer cycle has a separate leaf.
-/

namespace Proof.ExcessReduction

open SimpleGraph Spec Decomp Kempe

variable {V : Type} {G : SimpleGraph V} {p : V → V} {s : Set G.ConnectedComponent}

open Classical in
noncomputable def endpoint (s : Set G.ConnectedComponent) (x : V) :
    Option (G.ConnectedComponent ⊕ V) :=
  let C := G.connectedComponentMk x
  if C ∈ s then (if 5 ≤ C.supp.ncard then some (.inr x) else some (.inl C)) else none

theorem port_endpoint {x : V} :
    endpoint s x = none ↔ G.connectedComponentMk x ∉ s := by
  simp [endpoint]
  split <;> simp

theorem short_endpoint {x : V} {C : G.ConnectedComponent} :
    endpoint s x = some (.inl C) ↔ G.connectedComponentMk x = C ∧ C ∈ s ∧ C.supp.ncard < 5 := by
  simp only [endpoint]
  split_ifs <;> simp <;> grind

theorem long_endpoint {x y : V} :
    endpoint s x = some (.inr y) ↔ x = y ∧ G.connectedComponentMk x ∈ s ∧
      5 ≤ (G.connectedComponentMk x).supp.ncard := by
  simp only [endpoint]
  split_ifs <;> simp <;> grind

theorem right_bound [Finite V] (hr : (ports p s).ncard ≤ 4)
    (b : Option (G.ConnectedComponent ⊕ V)) :
    {e : inside p s | endpoint s e.val = b}.ncard ≤ 4 := by
  rcases b with _ | (C | x)
  · refine (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans hr
    exact fun e he => ⟨e.property, port_endpoint.mp he⟩
  · by_cases h : C.supp.ncard < 5
    · refine (Set.ncard_le_ncard_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans
        (show C.supp.ncard ≤ 4 from Nat.le_of_lt_succ h)
      exact fun _ he => (short_endpoint.mp he).1
    · have hem : {e : inside p s | endpoint s e.val = some (.inl C)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ he => h (short_endpoint.mp he).2.2
      rw [hem,Set.ncard_empty]; decide
  · apply le_trans _ (by decide : 1 ≤ 4)
    rw [Set.ncard_le_one]
    exact fun _ he _ hf => Subtype.ext ((long_endpoint.mp he).1.trans (long_endpoint.mp hf).1.symm)

theorem solve_layout [Fintype V] (hp : IsFourBlockPartition p)
    (hr : (ports p s).ncard ≤ 4) (f : Finset G.ConnectedComponent) (hf : (f : Set _) = s)
    {t : Rings (inside p s)} (ht : Layout p s f t) (hwin : Wins (shape t)) :
    ∃ c, InsideColouring p s c := by
  classical
  have hfs (C : G.ConnectedComponent) : C ∈ f ↔ C ∈ s := Set.ext_iff.mp hf C
  let L := fun e : inside p s => p e.val
  let R := fun e : inside p s => endpoint s e.val
  have left (i : V) : {e | L e = i}.ncard ≤ 4 := by
    have hq := fibre_le_of_occupied p (k := 4) (fun v => (hp v).le) i
    exact (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ he => he)
      Subtype.val_injective.injOn).trans hq
  have bound : Boundary R t := by
    refine ⟨ht.nodup, ?_⟩
    intro x hx y he
    obtain ⟨ha,hb⟩ := ht.mem x hx
    have h : R x = some (.inr x.val) :=
      long_endpoint.mpr ⟨rfl, (hfs _).mp ha, hb⟩
    exact Subtype.ext (long_endpoint.mp (he.trans h)).1
  obtain ⟨c,hc,hgood⟩ := hwin.solve bound left (right_bound hr)
  refine ⟨c,⟨fun x y e he => hc x trivial y trivial (.inl e) he, ?_, ?_⟩⟩
  · intro x y hx e
    by_cases h : 5 ≤ (G.connectedComponentMk x.val).supp.ncard
    · exact ht.edges c hgood x y
        ((hfs _).mpr hx) h e
    · have he : R x = R y :=
        (short_endpoint.mpr ⟨rfl,hx,lt_of_not_ge h⟩).trans
          (short_endpoint.mpr ⟨(same_component e).symm,hx,lt_of_not_ge h⟩).symm
      exact fun eq => e.ne (congrArg Subtype.val (hc x trivial y trivial (.inr he) eq))
  · intro x y hx hy e
    have he : R x = R y := (port_endpoint.mpr hx).trans (port_endpoint.mpr hy).symm
    exact hc x trivial y trivial (.inr he) e

theorem colour_inside [Fintype V] [DecidableRel G.Adj] (games : SmallGames)
    (hg : IsCycleUnion G) (hp : IsFourBlockPartition p) (hs : ∀ C ∈ s, IsCycleComponent G C)
    (hr : (ports p s).ncard ≤ 4) (he : excess s.toFinite.toFinset ≤ 4) :
    ∃ c, InsideColouring p s c := by
  obtain ⟨t,h⟩ := make_layout hg p hs s.toFinite.toFinset (by simp)
  exact solve_layout hp hr _ s.toFinite.coe_toFinset h (games _ h.long (by rwa [h.total]))

end Proof.ExcessReduction
