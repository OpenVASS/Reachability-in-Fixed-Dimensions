import Statements.RankFiveUpper
import Proofs.Upper.Carry.Theorem
import Proofs.Upper.Accounting.Uniform

/-! Project the ordinary instance back from its actual component
route. The uniform work constant also covers width zero. -/

namespace VASS.Ordinary

open Bounds Budget Raw Raw.Terminal.Mixed

theorem rank_five_upper : RankFiveUpper := by
  obtain ⟨c,hc⟩ := carry_five
  obtain ⟨a,ha⟩ := initial_size 0
  have hL : Within (elementaryFamily id) (initialSize 0) :=
    ⟨a,fun n => (show initialSize 0 n ≤ Profile.top 0 (initialSize 0 n) from
      Nat.le_add_left ..).trans (ha n)⟩
  obtain ⟨k,hk⟩ := hL.elementary c
  have witness : WitnessBound rankFive (fun _ => 3) := by
    refine ⟨k,?_⟩
    intro d A hd hr
    obtain ⟨s,hp,hg,hcap⟩ := route A (r := 5) hd hr 0
    have run := carry_closed hc hp (hcap 6 (by decide))
    obtain ⟨w,hw,len⟩ := hg.project _ _ _ run
    rw [hg.first,hg.last] at hw
    exact ⟨w,hw,len.trans (F_mono 3 (hk _))⟩
  refine ⟨witness,?_⟩
  obtain ⟨z,hz⟩ := witness
  obtain ⟨b,hb⟩ := budget_uniform z
  let q := b + budget z 3 2
  refine ⟨z,q,fun d A h => ⟨(A.decide_iff _ _).trans ⟨Short.reachable,hz d A h⟩,?_⟩⟩
  have cost : budget z 3 A.size ≤ cutoff 3 q A.size := by
    by_cases hs : 3 ≤ A.size
    · exact (hb 3 _ (by decide) hs).trans (F_mono 3
        (elementary_index (Nat.le_add_right ..) _))
    have := width_two A
    rw [show A.size = 2 by omega]
    exact (Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans (cutoff_ge _ _ _))
  exact (Nat.add_le_add_right (Nat.add_le_add_right (A.search_work _) _) _).trans cost

end VASS.Ordinary
