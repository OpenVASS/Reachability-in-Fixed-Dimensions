import Proofs.Upper.RankSchedule.Base

/-! Apply the induction to the actual component route. At rank i+1
the existing joint rank-three strategy already has index i. Only the
remaining routes invoke the top step. -/

namespace VASS.Ordinary

open Budget Bounds Raw Raw.Chain

variable {b : ℕ} {T : ℕ → Requests}

theorem PairedSteps.witness (step : PairedSteps b T) (hs : Stages b T) : EvenBound := by
  obtain ⟨c,hc⟩ := Reward.rank_three_ports.strategy.solve
  obtain ⟨a,ha⟩ := initial_size c
  obtain ⟨k,hk⟩ := schedule_bound b
  have hL : Within (elementaryFamily id) (initialSize c) :=
    ⟨a,fun n => (show initialSize c n ≤ Profile.top c (initialSize c n) from
      Nat.le_add_left ..).trans (ha n)⟩
  obtain ⟨e,he⟩ := hL.elementary k
  refine ⟨max a e,?_⟩
  intro d A hd hr
  have heq : d = 2*floorIndex d := by unfold evenCase at hd; unfold floorIndex; omega
  have hi : 3 ≤ floorIndex d := by unfold evenCase at hd; unfold floorIndex; omega
  let L := initialSize c A.size
  let j := floorIndex d
  obtain ⟨s,hp,hg,_⟩ := route A (width_cap A) hr c
  have run : s.Closed (cutoff j (max a e) A.size) := by
    by_cases h : above (j+2) s = 0
    · have hcap : s.Capped (j+1) := by
        intro r hgt
        exact Nat.eq_zero_of_le_zero ((antitone_above s (show j+2 ≤ r by omega)).trans_eq h)
      have hl : Profile.copies c ≤ L :=
        (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
      have hsmall := hc s L (j+1) hp hcap hl
      rw [show baseIndex 3 (j+1) = j by unfold baseIndex; change 3 ≤ j at hi; omega] at hsmall
      exact Exec.weaken hsmall (F_mono j ((ha _).trans (elementary_index (le_max_left _ _) _)))
    · obtain ⟨y,hy,hclosed⟩ := hk T hs j L s.Closed hi
        (step.start s L heq hi hp (Nat.pos_of_ne_zero h))
      have hel : elementary k L ≤ elementary e A.size := he _
      exact Exec.weaken hclosed (hy.trans (F_mono j
        (hel.trans (elementary_index (le_max_right _ _) _))))
  obtain ⟨w,hw,len⟩ := hg.project _ _ _ run
  rw [hg.first,hg.last] at hw
  exact ⟨w,hw,len⟩

theorem paired_reduction : PairedReduction := by
  obtain ⟨a,ha⟩ := paired_stages
  refine ⟨a,?_⟩
  intro b hb T step
  have h := step.witness (ha b hb T step)
  exact ⟨h,h.search,h.ceiling,h.general_search⟩

end VASS.Ordinary
