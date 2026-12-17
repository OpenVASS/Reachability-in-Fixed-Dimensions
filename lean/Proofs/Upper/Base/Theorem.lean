import Proofs.Upper.Base.Plain
import Proofs.Upper.Base.Shift

namespace VASS.Ordinary

variable {k : ℕ}

theorem BaseRankWitness.search (h : BaseRankWitness k) : BaseRankSearch k := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := budget_uniform c
  refine ⟨c,b,fun A r hr hcap => ⟨(A.decide_iff _ _).trans
    ⟨Short.reachable,hc A r hcap⟩,?_⟩⟩
  have hs := (Nat.add_le_add_right ((Nat.sub_le r k).trans hr) 2).trans (width_two A)
  apply le_trans _ (hb _ _ (Nat.le_add_left ..) hs)
  exact Nat.add_le_add_right (Nat.add_le_add_right (A.search_work _) _) _

theorem BaseRankWitness.all (h : BaseRankWitness k) : BaseWitness k := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun d A _ => hc A d (width_cap A)⟩

theorem BaseRankSearch.all (h : BaseRankSearch k) : BaseSearch k := by
  obtain ⟨c,b,hc⟩ := h
  exact ⟨c,b,fun d A _ => hc A d le_rfl (width_cap A)⟩

theorem Raw.PlainBase.witness (h : Raw.PlainBase k) : BaseRankWitness k :=
  (Raw.Chain.of_plain h).witness

theorem one_rank_witness : BaseRankWitness 1 := Raw.Line.plain_one.witness
theorem one_rank_search : BaseRankSearch 1 := one_rank_witness.search

/-- The index is d+1 in every positive dimension and two at width zero. -/
theorem one_base_witness : BaseWitness 1 := one_rank_witness.all
theorem one_base_search : BaseSearch 1 := one_rank_search.all

end VASS.Ordinary
