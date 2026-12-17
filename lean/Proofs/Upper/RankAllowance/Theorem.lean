import Proofs.Upper.RankAllowance.Chains

/-! Apply the unconditional estimates to general binary instances.
The same two constants work for all widths from five onward. -/

namespace VASS.Ordinary

open Budget Bounds Raw Raw.Terminal Raw.Terminal.Mixed

theorem high_width :
    WitnessBound (fun d _ => 7 ≤ d) reducedIndex := by
  obtain ⟨c,t,hc⟩ := Pair.broad_chains
  apply Pair.from_chains c t
  intro d A hd
  refine ⟨d,width_cap A,?_⟩
  intro L s hs cap
  rw [show reducedIndex d = d-3 by unfold reducedIndex; omega]
  exact hc hd hs cap

theorem reduced_upper : ReducedUpper := by
  obtain ⟨a,ha⟩ := high_width
  obtain ⟨b,hb⟩ := through_six.1
  have h : WitnessBound allCases reducedIndex := by
    refine ⟨a+b,?_⟩
    intro d A hd hr
    unfold allCases at hd
    by_cases h : 7 ≤ d
    · exact (ha d A h hr).mono (F_mono _ (elementary_index (Nat.le_add_right ..) _))
    rw [show reducedIndex d = ceilingIndex d by unfold reducedIndex ceilingIndex; omega]
    exact (hb d A ⟨hd,by omega⟩ hr).mono (F_mono _ (elementary_index (Nat.le_add_left ..) _))
  refine ⟨h,h.search ?_⟩
  intro d A hd
  have := A.width_le
  unfold allCases at hd
  unfold reducedIndex
  omega

theorem through_seven : ThroughSeven := by
  obtain ⟨a,ha⟩ := reduced_upper.1
  have h : WitnessBound throughSeven ceilingIndex := by
    refine ⟨a,?_⟩
    intro d A hd hr
    unfold throughSeven at hd
    rw [show ceilingIndex d = reducedIndex d by unfold ceilingIndex reducedIndex; omega]
    exact ha d A hd.1 hr
  refine ⟨h,h.search ?_⟩
  intro d A hd
  have := A.width_le
  unfold throughSeven at hd
  unfold ceilingIndex
  omega

end VASS.Ordinary
