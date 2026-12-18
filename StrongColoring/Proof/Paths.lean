import StrongColoring.Proof.Decomp
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.List.Chain

/-!
# Orders on paths and cycles

A longest simple path starting at a vertex of degree at most one exhausts
its component. In the regular case we use the order of a cycle walk.
-/

namespace Proof.Decomp

open SimpleGraph Spec

variable {V : Type} {G : SimpleGraph V}

/-- The list exhibits every required edge, in one direction or the other. -/
def Covers (G : SimpleGraph V) (l : List V) (s : Set V) : Prop :=
  ∀ x ∈ s, ∀ y, G.Adj x y → [x, y] <:+: l ∨ [y, x] <:+: l

private theorem walk_pair {x y u v : V} {p : G.Walk x y} (h : p.toSubgraph.Adj u v) :
    [u, v] <:+: p.support ∨ [v, u] <:+: p.support := by
  rw [Walk.adj_toSubgraph_iff_mem_edges] at h
  induction p with
  | nil => simp at h
  | @cons a b c e p ih =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rw [Walk.support_cons]
    rcases h with h | h
    · have hi : [a, b] <:+: a :: p.support := by
        rw [← p.cons_tail_support]
        exact ⟨[], p.support.tail, rfl⟩
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl hi
      · exact .inr hi
    · exact (ih h).imp List.infix_cons List.infix_cons

variable [Fintype V] [DecidableRel G.Adj]

private theorem longest_from (G : SimpleGraph V) (x : V) :
    ∃ (y : V) (p : G.Walk x y), p.IsPath ∧ ∀ z, G.Adj y z → z ∈ p.support := by
  let s := {n | ∃ (y : V) (p : G.Walk x y), p.IsPath ∧ p.length = n}
  have fin : s.Finite := (Set.finite_lt_nat (Fintype.card V)).subset (by
    rintro _ ⟨y, p, hp, rfl⟩
    exact hp.length_lt)
  obtain ⟨_, ⟨⟨y, p, hp, rfl⟩, hmax⟩⟩ :=
    fin.exists_maximal ⟨0, x, Walk.nil, by simp⟩
  refine ⟨y, p, hp, ?_⟩
  intro z e
  by_contra hz
  have h := hmax (show p.length + 1 ∈ s from
    ⟨z, p.concat e, hp.concat hz e, p.length_concat e⟩) (Nat.le_succ _)
  omega

private theorem path_edges (hd : ∀ v, G.degree v ≤ 2) {x y : V} (hx : G.degree x ≤ 1)
    {p : G.Walk x y} (hp : p.IsPath) (hmax : ∀ z, G.Adj y z → z ∈ p.support)
    {a b : V} (ha : a ∈ p.support) (e : G.Adj a b) : p.toSubgraph.Adj a b := by
  have sat (u : V) (hu : u ∈ p.support) (hne : u ≠ y) :
      p.toSubgraph.neighborSet u = G.neighborSet u := by
    refine Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset u) ?_
    rw [neighbor_ncard]
    by_cases hux : u = x
    · subst u
      rw [hp.neighborSet_toSubgraph_startpoint (fun h => hne h.eq), Set.ncard_singleton]
      exact hx
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two (i := i)
      (fun h => hux (by rw [h, p.getVert_zero])) (lt_of_le_of_ne hi (fun h => hne (by rw [h, p.getVert_length])))]
    exact hd _
  by_cases hay : a = y
  · subst a
    have : y ∈ p.toSubgraph.neighborSet b := by
      rw [sat _ (hmax b e) e.ne.symm]
      exact e.symm
    exact (p.toSubgraph.adj_comm _ _).mp this
  · change b ∈ p.toSubgraph.neighborSet a
    rw [sat _ ha hay]
    exact e

theorem path_layout (hd : ∀ v, G.degree v ≤ 2) (C : G.ConnectedComponent)
    (hn : ¬ ∀ v, G.connectedComponentMk v = C → G.degree v = 2) :
    ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l ↔ G.connectedComponentMk v = C) ∧
      Covers G l C.supp := by
  push Not at hn
  obtain ⟨x, hx, hd'⟩ := hn
  subst C
  obtain ⟨y, p, hp, hmax⟩ := longest_from G x
  have hx : G.degree x ≤ 1 := by have := hd x; omega
  have sub := component_closed (G := G) (s := {v | v ∈ p.support}) p.start_mem_support
    (fun _ hu _ e => Walk.mem_support_of_adj_toSubgraph (path_edges hd hx hp hmax hu e).symm)
  refine ⟨p.support, hp.support_nodup, ?_, fun _ ha _ e =>
    walk_pair (path_edges hd hx hp hmax (sub ha) e)⟩
  intro v
  refine ⟨fun hv => ?_, fun hv => sub hv⟩
  obtain ⟨q, _, _⟩ := Walk.mem_support_iff_exists_append.mp hv
  exact ConnectedComponent.sound (show G.Reachable x v from ⟨q⟩).symm

/-- Concatenating components only adds constraints between consecutive paths. -/
theorem forest_layout (hg : IsOneTriangleLinearForest G) :
    ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l ↔ ¬IsTriangleComponent G (G.connectedComponentMk v)) ∧
      Covers G l {v | ¬IsTriangleComponent G (G.connectedComponentMk v)} := by
  classical
  suffices h : ∀ s : Finset G.ConnectedComponent, (∀ c ∈ s, ¬IsTriangleComponent G c) →
      ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l ↔ G.connectedComponentMk v ∈ s) ∧
        Covers G l {v | G.connectedComponentMk v ∈ s} by
    simpa using h (Finset.univ.filter (fun c => ¬IsTriangleComponent G c)) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨[], by simp, by simp, by simp [Covers]⟩
  | @insert c s hc ih =>
    intro hs
    obtain ⟨l, hl, ml, el⟩ := path_layout hg.1 c
      (fun h => hs c (Finset.mem_insert_self _ _) (hg.2.1 c h))
    obtain ⟨r, hr, mr, er⟩ := ih (fun d hd => hs d (Finset.mem_insert_of_mem hd))
    refine ⟨l ++ r, List.nodup_append.mpr ⟨hl, hr, ?_⟩, by simp [ml, mr], ?_⟩
    · rintro a ha _ hb rfl
      exact hc ((ml a).mp ha ▸ (mr a).mp hb)
    · intro x hx y e
      rcases Finset.mem_insert.mp hx with h | h
      · exact (el _ h _ e).imp (·.trans List.infix_append_left) (·.trans List.infix_append_left)
      · exact (er _ h _ e).imp (·.trans List.infix_append_right) (·.trans List.infix_append_right)

theorem isCycles (hg : IsCycleUnion G) : G.IsCycles := by
  intro x hx
  rw [neighbor_ncard]
  rcases hg x with h | h
  · exact False.elim ((G.degree_eq_zero_iff_notMem_support x).mp h hx)
  · exact h

theorem cycle_layout (hg : IsCycleUnion G) (C : G.ConnectedComponent)
    (hc : IsCycleComponent G C) :
    ∃ (x : V) (l : List V), (x :: l).Nodup ∧
      (∀ v, v ∈ x :: l ↔ G.connectedComponentMk v = C) ∧
      (x :: l).length = C.supp.ncard ∧ Covers G (x :: l ++ [x]) C.supp := by
  classical
  obtain ⟨x, hx⟩ := C.nonempty_supp
  have hn : (G.neighborSet x).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by
    rw [neighbor_ncard, regular_of_cycle hg hc x hx]
    decide)
  obtain ⟨p, hp, he⟩ := (isCycles hg).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hx hn
  let q := p.dropLast
  have hq : q.support.Nodup := by
    rw [show q.support = p.support.dropLast from Walk.support_dropLast hp.not_nil]
    exact p.tail_support_perm_dropLast_support.nodup_iff.mp hp.support_nodup
  have eq : q.support ++ [x] = p.support := Walk.support_dropLast_concat hp.not_nil
  have hm (v : V) : v ∈ q.support ↔ G.connectedComponentMk v = C := by
    rw [← C.mem_supp_iff, ← he, Walk.mem_verts_toSubgraph, ← eq]
    simp only [List.mem_append, List.mem_singleton]
    exact ⟨Or.inl, fun h => h.elim id (fun h => h.symm ▸ q.start_mem_support)⟩
  refine ⟨x, q.support.tail, ?_, ?_, ?_, ?_⟩ <;> rw [q.cons_tail_support]
  · exact hq
  · exact hm
  · rw [← List.toFinset_card_of_nodup hq, ← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Finset.mem_coe, List.mem_toFinset, hm, C.mem_supp_iff]
  · rw [eq]
    intro a ha b e
    exact walk_pair ((hp.adj_toSubgraph_iff_of_isCycles (isCycles hg)
      (show a ∈ p.toSubgraph.verts from he.symm ▸ ha) b).mpr e)

end Proof.Decomp
