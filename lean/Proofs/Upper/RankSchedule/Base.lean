import Statements.PairedSteps
import Proofs.Upper.RankSchedule.Theorem
import Proofs.Upper.Gap.Top
import Proofs.Upper.TapeCode.Theorem

/-! Discharge the ordinary terminal requests with the proved
rank-three port theorem. The bound does not fix the interior ports. -/

namespace VASS.Ordinary

open Budget Raw Raw.Chain

theorem ordinary_end : ∃ c, ∀ x P, OrdinaryEnd x P → ∃ y ≤ elementary c x, P y := by
  obtain ⟨c,hc⟩ := Reward.rank_three_ports.strategy
  refine ⟨c,?_⟩
  rintro x P ⟨d,s,h,hs,hP⟩
  rcases hc s x h with done | ⟨r,_,e⟩
  · exact ⟨_,le_rfl,hP _ done⟩
  · obtain ⟨i,hi,hr,_⟩ := e.higher
    have he := (antitone_above s (show 4 ≤ i by omega)).trans_eq hs
    exact False.elim (Nat.not_lt_zero _ (hr.trans_le he))

theorem paired_stages :
    ∃ a, ∀ b, a ≤ b → ∀ T, PairedSteps b T → Stages b T := by
  obtain ⟨a,ha⟩ := ordinary_end
  refine ⟨a,fun b hb T h => ⟨h.toRecursiveStages,?_⟩⟩
  intro x P hp
  rcases h.bottom x P hp with e | solved
  · obtain ⟨y,hy,py⟩ := ha x P e
    exact ⟨y,hy.trans (elementary_index hb x),py⟩
  · exact solved

theorem three_rank_bounds : ThreeRankBounds := by
  have h := Reward.rank_three_ports
  have t := h.strategy.top
  exact ⟨h.witness,h.witness.search,t,t.search,rank_three_consequences h⟩

theorem lower_ranks_bound : LowerRanksBound := by
  have h := Reward.rank_three_ports
  obtain ⟨c,hc⟩ := h.witness
  obtain ⟨a,ha⟩ := h.strategy.top
  have hw : WitnessBound lowerRanks floorIndex := by
    refine ⟨max c a,?_⟩
    intro d A hyp hr
    have hi : 3 ≤ floorIndex d := by
      have := hyp.1
      unfold floorIndex
      omega
    rcases hyp.2 with cap | slot
    · obtain ⟨w,run,len⟩ := hc A _ cap hr
      rw [show baseIndex 3 (floorIndex d + 1) = floorIndex d by unfold baseIndex; omega] at len
      exact ⟨w,run,len.trans (F_mono _ (elementary_index (le_max_left _ _) _))⟩
    · obtain ⟨w,run,len⟩ := ha A _ slot hr
      rw [show topIndex 3 (floorIndex d + 2) = floorIndex d by unfold topIndex baseIndex; omega] at len
      exact ⟨w,run,len.trans (F_mono _ (elementary_index (le_max_right _ _) _))⟩
  refine ⟨hw,hw.search ?_⟩
  intro d A h
  have := h.1
  have := A.width_le
  unfold floorIndex
  omega

end VASS.Ordinary
