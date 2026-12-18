import StrongColoring.Proof.Outside
import StrongColoring.Proof.BoundaryGame
import Mathlib.GroupTheory.Perm.Basic

/-!
# Repacking and gluing across at most four ports

All vertices in a block touched by the chosen cycles belong to the inside.
Only its ports still carry outside edges. A permutation of inside vertices
puts the ports into a single block in the outside instance. A permutation of
colours then makes the two colourings agree on every port.
-/

namespace Proof.ExcessReduction

open SimpleGraph Spec Decomp Kempe

variable {V : Type} {G : SimpleGraph V} {p : V → V} {s : Set G.ConnectedComponent}

def inside (p : V → V) (s : Set G.ConnectedComponent) : Set V :=
  {x | p x ∈ blocks p s}

theorem inside_of_mem {x : V} (h : G.connectedComponentMk x ∈ s) : x ∈ inside p s :=
  ⟨x,h,rfl⟩

theorem same_block {x y : V} (hx : x ∈ inside p s) (he : p x = p y) : y ∈ inside p s :=
  show p y ∈ blocks p s by rw [← he]; exact hx

def Repacked (p : V → V) (s : Set G.ConnectedComponent) (q : V → V) : Prop :=
  (∀ x ∉ inside p s, q x = p x) ∧ (∀ x ∈ ports p s, ∀ y ∈ ports p s, q x = q y)

theorem repack [Fintype V] (hp : IsFourBlockPartition p)
    (hr : (ports p s).ncard ≤ 4) :
    ∃ q, IsFourBlockPartition q ∧ Repacked p s q := by
  classical
  rcases (ports p s).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · exact ⟨p,hp,fun _ _ => rfl,by simp [he]⟩
  let b := {v | p v = p x}
  obtain ⟨f⟩ : Nonempty (ports p s ↪ b) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, hp]; exact hr)
  let a : ports p s → inside p s := fun v => ⟨v.val,v.property.1⟩
  let d : ports p s → inside p s := fun v =>
    ⟨(f v).val, same_block hx.1 (Eq.symm (f v).property)⟩
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair a d
    (fun _ _ eq => Subtype.ext (congrArg (fun v : inside p s => v.val) eq))
    (fun _ _ eq => f.injective (Subtype.ext (congrArg (fun v : inside p s => v.val) eq)))
  let τ : Equiv.Perm V := Equiv.Perm.ofSubtype σ
  have ht (v : V) (hv : v ∈ ports p s) : p (τ v) = p x := by
    have e : τ v = (σ (a ⟨v,hv⟩)).val :=
      Equiv.Perm.ofSubtype_apply_of_mem σ (show v ∈ inside p s from hv.1)
    rw [e, hσ]
    exact (f ⟨v,hv⟩).property
  refine ⟨p ∘ τ,?_,?_,fun v hv w hw => (ht v hv).trans (ht w hw).symm⟩
  · intro v
    change (τ ⁻¹' {w | p w = p (τ v)}).ncard = 4
    rw [Set.ncard_preimage_of_injective_subset_range τ.injective
      (fun y _ => τ.surjective y), hp]
  · intro v hv
    exact congrArg p (Equiv.Perm.ofSubtype_apply_of_not_mem σ hv)

structure InsideColouring (p : V → V) (s : Set G.ConnectedComponent)
    (c : inside p s → Colour) : Prop where
  block : ∀ x y, p x.val = p y.val → c x = c y → x = y
  cycle : ∀ x y, G.connectedComponentMk x.val ∈ s → G.Adj x.val y.val → c x ≠ c y
  distinct : ∀ x y, G.connectedComponentMk x.val ∉ s → G.connectedComponentMk y.val ∉ s →
    c x = c y → x = y

theorem glue [Finite V] {q : V → V} (hq : Repacked p s q)
    {c : inside p s → Colour} (hc : InsideColouring p s c)
    (hd : (outside G s ⊔ cliquesOf q).Colorable 4) :
    (G ⊔ cliquesOf p).Colorable 4 := by
  classical
  obtain ⟨d⟩ := hd
  let a : ports p s → inside p s := fun v => ⟨v.val,v.property.1⟩
  have hi : Function.Injective (c ∘ a) := by
    intro x y eq
    exact Subtype.ext (congrArg (fun v : inside p s => v.val)
      (hc.distinct (a x) (a y) x.property.2 y.property.2 eq))
  have hj : Function.Injective (fun v : ports p s => d v.val) := by
    intro x y eq
    apply Subtype.ext
    by_contra hxy
    exact d.valid (Or.inr ((cliquesOf_adj_iff _ _ _).mpr
      ⟨hxy,hq.2 x.val x.property y.val y.property⟩)) eq
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair _ _ hi hj
  let g (x : V) := if hx : x ∈ inside p s then π (c ⟨x,hx⟩) else d x
  have gin (x : V) (hx : x ∈ inside p s) : g x = π (c ⟨x,hx⟩) := by simp [g,hx]
  have gout (x : V) (hx : G.connectedComponentMk x ∉ s) : g x = d x := by
    by_cases h : x ∈ inside p s
    · rw [gin x h]; exact hπ ⟨x,h,hx⟩
    · simp [g,h]
  refine ⟨Coloring.mk g ?_⟩
  intro x y he
  rw [sup_adj, cliquesOf_adj_iff] at he
  rcases he with e | ⟨hne,e⟩
  · by_cases h : G.connectedComponentMk x ∈ s
    · have h' : G.connectedComponentMk y ∈ s := (same_component e) ▸ h
      rw [gin x (inside_of_mem h),gin y (inside_of_mem h')]
      exact fun eq => hc.cycle _ _ h e (π.injective eq)
    · have h' : G.connectedComponentMk y ∉ s := (same_component e) ▸ h
      rw [gout x h,gout y h']
      exact d.valid (.inl ⟨e,h⟩)
  · by_cases h : x ∈ inside p s
    · rw [gin x h,gin y (same_block h e)]
      exact fun eq => hne (congrArg Subtype.val (hc.block _ _ e (π.injective eq)))
    · have h' : y ∉ inside p s := fun hy => h (same_block hy e.symm)
      rw [gout x (fun hx => h (inside_of_mem hx)),gout y (fun hy => h' (inside_of_mem hy))]
      exact d.valid (.inr ((cliquesOf_adj_iff q x y).mpr ⟨hne, by rw [hq.1 x h,hq.1 y h',e]⟩))

end Proof.ExcessReduction
