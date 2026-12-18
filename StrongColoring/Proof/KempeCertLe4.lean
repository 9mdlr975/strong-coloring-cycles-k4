import StrongColoring.Proof.LongCycles
import StrongColoring.Proof.CertLe4.Completeness

/-!
# Cycles of total excess at most four

The possible nonempty multisets of positive excesses are the partitions
of one, two, three and four. There are eleven, with no bound on the number
of vertices in the interior bipartite multigraph.
-/

namespace Proof.KempeCertLe4

open Kempe CertLe4

theorem permute {s t : List ℕ} (p : s.Perm t) (h : Wins s) : Wins t := by
  intro w hw hb ho
  have he : s.Perm (w.map List.length) := by rw [← hw] at p; exact p
  have hlift : Relation.Comp (fun a b => a = List.map List.length b) List.Perm s w := by
    rw [List.eq_map_comp_perm]
    exact he
  obtain ⟨v,hv,hp⟩ := hlift
  rw [← p.sum_eq] at hb
  exact h v hv.symm ((Packed.reorder hp.symm).within hb) (ho.perm hp.symm)

theorem LemmaCLeFour : SmallGames := by
  intro s h hc
  match s with
  | [] => exact wins_empty
  | [a] =>
    simp [cost] at hc
    simp at h
    have e : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
    rcases e with rfl | rfl | rfl | rfl
    · exact won5
    · exact won6
    · exact won7
    · exact won8
  | [a,b] =>
    simp [cost] at hc
    simp at h
    have e : (a = 5 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5) ∨
        (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5) ∨ (a = 6 ∧ b = 6) := by omega
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact won55
    · exact won56
    · exact permute (List.Perm.swap _ _ _) won56
    · exact won57
    · exact permute (List.Perm.swap _ _ _) won57
    · exact won66
  | [a,b,c] =>
    simp [cost] at hc
    simp at h
    have e : (a = 5 ∧ b = 5 ∧ c = 5) ∨ (a = 5 ∧ b = 5 ∧ c = 6) ∨
        (a = 5 ∧ b = 6 ∧ c = 5) ∨ (a = 6 ∧ b = 5 ∧ c = 5) := by omega
    rcases e with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact won555
    · exact won556
    · exact permute (.cons 5 (.swap _ _ _)) won556
    · exact permute (List.perm_middle (l₁ := [5,5]) (l₂ := [])) won556
  | [a,b,c,d] =>
    simp [cost] at hc
    simp at h
    have e : a = 5 ∧ b = 5 ∧ c = 5 ∧ d = 5 := by omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    exact won5555
  | a::b::c::d::e::t =>
    simp [cost] at hc
    simp at h
    omega

end Proof.KempeCertLe4
