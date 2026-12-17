import Proofs.Upper.MixedDescent.Chain
import Proofs.Upper.Descent.Theorem

/-! From an arbitrary accepting run to the component chain and back.
The projection restores the two designated configurations. -/

namespace VASS.Ordinary

open Bounds Budget Raw Raw.Chain

theorem six_upper : SixUpper := by
  obtain ⟨c,hc⟩ := six_chain
  obtain ⟨a,ha⟩ := initial_size 0
  have hL : Within (elementaryFamily id) (initialSize 0) :=
    ⟨a,fun n => (show initialSize 0 n ≤ Profile.top 0 (initialSize 0 n) from
      Nat.le_add_left ..).trans (ha n)⟩
  obtain ⟨k,hk⟩ := hL.elementary c
  have witness : WitnessBound sixCase floorIndex := by
    refine ⟨k,?_⟩
    intro d A hd hr
    obtain ⟨s,hp,hg,_⟩ := route A (width_cap A) hr 0
    obtain ⟨w,hw,len⟩ := hg.project _ _ _ (hc s hd hp)
    rw [hg.first,hg.last] at hw
    have h₃ : floorIndex d = 3 := by unfold sixCase at hd; rw [hd]; rfl
    rw [h₃]
    exact ⟨w,hw,len.trans (F_mono 3 (hk _))⟩
  refine ⟨witness,witness.search ?_⟩
  intro d A hd
  have := A.width_le
  unfold sixCase at hd
  unfold floorIndex
  omega

theorem through_six : ThroughSix := by
  obtain ⟨c,hc⟩ := six_upper.1
  have witness : WitnessBound fiveOrSix ceilingIndex := by
    refine ⟨c+4,?_⟩
    intro d A hd hr
    unfold fiveOrSix at hd
    have he : ceilingIndex d = 3 := by unfold ceilingIndex; omega
    rw [he]
    by_cases h : d = 6
    · have g := hc d A h hr
      rw [show floorIndex d = 3 by unfold floorIndex; omega] at g
      exact g.mono (F_mono 3 (elementary_pad (by omega) c))
    apply (A.extend_short _).mp
    have g := hc _ A.extend (show d+1 = 6 by omega) (A.extend_reachable.mpr hr)
    rw [show floorIndex (d+1) = 3 by unfold floorIndex; omega] at g
    have hl : A.extend.size ≤ 3*A.size+3 := by
      rw [A.size_extend]
      have := A.count_le
      omega
    exact g.mono (F_mono 3 (elementary_pad hl c))
  refine ⟨witness,witness.search ?_⟩
  intro d A hd
  have := A.width_le
  unfold fiveOrSix at hd
  unfold ceilingIndex
  omega

end VASS.Ordinary
