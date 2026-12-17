import Proofs.Upper.Descent.Route

/-! The bound for a supplied rank cap uses no algorithm for computing
the rank. Taking the width itself yields unrestricted deterministic search. -/

namespace VASS.Ordinary

theorem rank_witness : RankWitness := by
  obtain ⟨c,hc⟩ := Raw.Chain.solve
  exact project_bound (· + 2) c hc

theorem width_two {d : ℕ} (A : Instance d) : d+2 ≤ A.size := by
  unfold Instance.size Config.size
  omega

theorem rank_search : RankSearch := by
  obtain ⟨c,hc⟩ := rank_witness
  obtain ⟨b,hb⟩ := budget_uniform c
  refine ⟨c,b,fun A r hr hcap => ⟨(A.decide_iff _ _).trans
    ⟨Short.reachable,hc A r hcap⟩,?_⟩⟩
  have hs := (Nat.add_le_add_right hr 2).trans (width_two A)
  apply le_trans _ (hb _ _ (Nat.le_add_left ..) hs)
  exact Nat.add_le_add_right (Nat.add_le_add_right (A.search_work _) _) _

theorem width_cap {d : ℕ} (A : Instance d) : ComponentCap A.graph d :=
  fun H _ _ _ _ => cycleRank_le H

theorem direct_witness : DirectWitness := by
  obtain ⟨c,hc⟩ := rank_witness
  exact ⟨c,fun d A _ => hc A d (width_cap A)⟩

theorem direct_search : DirectSearch := by
  obtain ⟨c,b,hc⟩ := rank_search
  exact ⟨c,b,fun d A _ => hc A d le_rfl (width_cap A)⟩

end VASS.Ordinary
