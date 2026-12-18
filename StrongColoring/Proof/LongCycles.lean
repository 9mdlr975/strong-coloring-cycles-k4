import StrongColoring.Proof.Ports
import StrongColoring.Proof.Paths

/-!
# The long cycles as a terminal boundary

For every component of length at least five choose a cyclic order on its
inside vertices. The total excess of the resulting list is exactly the
component excess, since smaller cycles contribute zero.
-/

namespace Proof.Kempe

def cost (s : List ℕ) := (s.map fun n => n - 4).sum

/-- The finite statement needed by the inside construction. -/
def SmallGames : Prop :=
  ∀ s : List ℕ, (∀ n ∈ s, 5 ≤ n) → cost s ≤ 4 → Wins s

end Proof.Kempe

namespace Proof.ExcessReduction

open SimpleGraph Spec Decomp Kempe

variable {V : Type} {G : SimpleGraph V} {p : V → V} {s : Set G.ConnectedComponent}

structure Order (p : V → V) (s : Set G.ConnectedComponent)
    (C : G.ConnectedComponent) (l : List (inside p s)) : Prop where
  nodup : l.Nodup
  mem : ∀ x ∈ l, G.connectedComponentMk x.val = C
  length : l.length = C.supp.ncard
  edges : ∀ c : inside p s → Colour, cyclic (l.map c) →
    ∀ x y : inside p s, G.connectedComponentMk x.val = C → G.Adj x.val y.val → c x ≠ c y

structure Layout (p : V → V) (s : Set G.ConnectedComponent)
    (f : Finset G.ConnectedComponent) (t : Rings (inside p s)) : Prop where
  nodup : t.flatten.Nodup
  mem : ∀ x ∈ t.flatten, G.connectedComponentMk x.val ∈ f ∧
    5 ≤ (G.connectedComponentMk x.val).supp.ncard
  long : ∀ n ∈ shape t, 5 ≤ n
  total : cost (shape t) = excess f
  edges : ∀ c : inside p s → Colour, Good (draw c t) → ∀ x y : inside p s,
    G.connectedComponentMk x.val ∈ f → 5 ≤ (G.connectedComponentMk x.val).supp.ncard →
    G.Adj x.val y.val → c x ≠ c y

variable [Fintype V] [DecidableRel G.Adj]

private theorem make_order (hg : IsCycleUnion G) (p : V → V) {C : G.ConnectedComponent}
    (hc : IsCycleComponent G C) (hs : C ∈ s) :
    ∃ l, Order p s C l := by
  classical
  obtain ⟨x,l,hd,hm,hcard,he⟩ := cycle_layout hg C hc
  have hi (v : V) (hv : v ∈ x::l) : v ∈ inside p s :=
    inside_of_mem (by rw [(hm v).mp hv]; exact hs)
  let a := (x::l).attachWith (· ∈ inside p s) hi
  have eq : a.map Subtype.val = x::l := by simp [a]
  have hmem (z) (hz : z ∈ a) : G.connectedComponentMk z.val = C :=
    (hm z.val).mp (eq ▸ List.mem_map_of_mem hz)
  refine ⟨a,⟨List.Nodup.of_map Subtype.val (by rw [eq]; exact hd), hmem, ?_, ?_⟩⟩
  · rw [← List.length_map (as := a) Subtype.val, eq, hcard]
  · intro c h u v hu e
    let d (z : V) : Colour := if hz : z ∈ inside p s then c ⟨z,hz⟩ else 0
    have heq : (x::l).map d = a.map c := by
      rw [← eq, List.map_map]
      exact List.map_congr_left (fun z _ => by simp [d, z.property])
    rw [← heq, List.map_cons, cyclic] at h
    have hchain : (x :: l ++ [x]).IsChain (fun i j => d i ≠ d j) := by
      rw [← List.isChain_map d]
      simpa using h
    have valid : d u.val ≠ d v.val := by
      rcases he u.val hu v.val e with huv | hvu
      · exact (List.isChain_pair (R := fun i j => d i ≠ d j)).mp (hchain.infix huv)
      · exact Ne.symm ((List.isChain_pair (R := fun i j => d i ≠ d j)).mp (hchain.infix hvu))
    simpa [d,u.property,v.property] using valid

theorem make_layout (hg : IsCycleUnion G) (p : V → V) (hs : ∀ C ∈ s, IsCycleComponent G C)
    (f : Finset G.ConnectedComponent) (hf : ∀ C ∈ f, C ∈ s) :
    ∃ t, Layout p s f t := by
  classical
  induction f using Finset.induction_on with
  | empty =>
    exact ⟨[],⟨by simp,by simp,by simp [shape],by simp [cost,shape,excess],by simp⟩⟩
  | @insert C f hc ih =>
    obtain ⟨t,h⟩ := ih (fun D hD => hf D (Finset.mem_insert_of_mem hD))
    have hC := hf C (Finset.mem_insert_self _ _)
    by_cases hlong : 5 ≤ C.supp.ncard
    · obtain ⟨l,hl⟩ := make_order hg p (hs C hC) hC
      refine ⟨l::t,⟨?_,?_,?_,?_,?_⟩⟩
      · rw [List.flatten_cons, List.nodup_append]
        refine ⟨hl.nodup,h.nodup,?_⟩
        rintro a ha _ hb rfl
        exact hc ((hl.mem a ha) ▸ (h.mem a hb).1)
      · intro x hx
        rw [List.flatten_cons, List.mem_append] at hx
        rcases hx with hx | hx
        · rw [hl.mem x hx]
          exact ⟨Finset.mem_insert_self _ _, hlong⟩
        · exact ⟨Finset.mem_insert_of_mem (h.mem x hx).1, (h.mem x hx).2⟩
      · intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · rwa [hl.length]
        · exact h.long n hn
      · change l.length - 4 + cost (shape t) = _
        rw [hl.length, h.total, excess, excess, Finset.sum_insert hc]
      · intro c hg' x y hx hy e
        obtain ⟨hu,hv⟩ := (good_cons (l.map c) (draw c t)).mp hg'
        rcases Finset.mem_insert.mp hx with hx | hx
        · exact hl.edges c hu x y hx e
        · exact h.edges c hv x y hx hy e
    · refine ⟨t,⟨h.nodup,?_,h.long,?_,?_⟩⟩
      · exact fun x hx => ⟨Finset.mem_insert_of_mem (h.mem x hx).1,(h.mem x hx).2⟩
      · rw [h.total, excess, excess, Finset.sum_insert hc, Nat.sub_eq_zero_of_le (by omega), zero_add]
      · intro c hg' x y hx hy e
        rcases Finset.mem_insert.mp hx with hx | hx
        · rw [hx] at hy
          exact (hlong hy).elim
        · exact h.edges c hg' x y hx hy e

end Proof.ExcessReduction
