import Statements.GapTop
import Proofs.Upper.Single.Cost

/-! A single top component saves a rank level, including for
strongly connected inputs with arbitrarily sparse successful runs. -/

namespace VASS.Ordinary

open Raw Bounds

variable {k : ℕ}

theorem Raw.Chain.Strategy.top (h : Chain.Strategy k) : TopRankWitness k := by
  obtain ⟨a,ha⟩ := cap_bound h
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := ((h.add ((Within.const 2).pow h)).add (.const 1)).elementary a
  refine ⟨c,?_⟩
  rintro d A r ht ⟨w,hw⟩
  let L := A.size + 2^A.size + 1
  let J : Journey d := ⟨A.graph,w,A.source,A.target⟩
  have hL : A.size ≤ L := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have h₂ : 2^A.size ≤ L := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hd : Data J L := ⟨A.count_le.trans hL,
    fun _ h _ => (A.change_lt h _).le.trans h₂,hw,
    fun i => (A.endpoint_lt A.source_le i).le.trans h₂,
    fun i => (A.endpoint_lt A.target_le i).le.trans h₂⟩
  obtain ⟨u,hu,hm⟩ := ha J L r (Nat.succ_pos _) (A.width_le.trans hL) hd ht
  exact ⟨u,hu,hm.trans (F_mono _ (show elementary a L ≤ elementary c A.size from hc A.size))⟩

theorem TopRankWitness.search (h : TopRankWitness k) : TopRankSearch k := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := budget_uniform c
  refine ⟨c,b,fun A r hr ht => ⟨(A.decide_iff _ _).trans
    ⟨Short.reachable,hc A r ht⟩,?_⟩⟩
  have hs : topIndex k r ≤ A.size := by
    have := width_two A
    unfold topIndex baseIndex
    omega
  apply le_trans _ (hb _ _ (Nat.le_add_left ..) hs)
  exact Nat.add_le_add_right (Nat.add_le_add_right (A.search_work _) _) _

theorem TopRankWitness.all (h : TopRankWitness k) : WitnessBound connected (topIndex k) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun d A h => hc A d (full_top h)⟩

theorem TopRankSearch.all (h : TopRankSearch k) : SearchBound connected (topIndex k) := by
  obtain ⟨c,b,hc⟩ := h
  exact ⟨c,b,fun d A h => hc A d le_rfl (full_top h)⟩

theorem singleIndex_eq : singleIndex = topIndex 2 := by
  funext d
  exact congrFun planarIndex_eq _

theorem single_top : TopRankWitness 2 :=
  Chain.Strategy.top scheme_two.model.step

theorem single_rank_witness : SingleRankWitness := by
  rw [SingleRankWitness,singleIndex_eq]
  exact single_top

theorem single_rank_search : SingleRankSearch := by
  rw [SingleRankSearch,singleIndex_eq]
  exact single_top.search

theorem single_witness : SingleWitness := by
  rw [SingleWitness,singleIndex_eq]
  exact single_top.all

theorem single_search : SingleSearch := by
  rw [SingleSearch,singleIndex_eq]
  exact single_top.search.all

end VASS.Ordinary
