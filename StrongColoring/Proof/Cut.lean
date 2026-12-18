import StrongColoring.Proof.Inside

/-!
# The bounded-excess cut

For the twelve-triangle bound any family witnessing failure of the Hall
condition suffices. Its deficit costs at least eight slots, leaving at most
four for the sum of the excess and the number of ports.
-/

namespace Proof.ExcessReduction

open SimpleGraph Spec Decomp Kempe

theorem cut_bound {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : V → V}
    (hg : IsCycleUnion G) (hp : IsFourBlockPartition p)
    {s : Set G.ConnectedComponent} (hs : ∀ C ∈ s, IsCycleComponent G C)
    (hd : (blocks p s).ncard + 1 < s.ncard) :
    8 + excess s.toFinite.toFinset + (ports p s).ncard ≤ triangleCount G := by
  have h := interface_bound hg p hp s hs
  unfold excess
  omega

theorem reduce (games : SmallGames) : Conditional.ExcessReductionStep := by
  classical
  intro n ih V _ G _ p hg hp ht hn hd
  unfold CycleBlockHallDeficiencyLeOne at hd
  push Not at hd
  obtain ⟨s,hs,hbad⟩ := hd
  change (blocks p s).ncard + 1 < s.ncard at hbad
  have hne : s.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  have hc := cut_bound hg hp hs hbad
  have hr : (ports p s).ncard ≤ 4 := by omega
  have he : excess s.toFinite.toFinset ≤ 4 := by omega
  obtain ⟨q,hq,hrp⟩ := repack hp hr
  have hout := ih V (outside G s) q (outside_degree hg) hq ((outside_triangles hg).trans ht)
    ((outside_cycles hg hs hne).trans_eq hn)
  obtain ⟨c,hc'⟩ := colour_inside games hg hp hs hr he
  exact glue hrp hc' hout

end Proof.ExcessReduction
