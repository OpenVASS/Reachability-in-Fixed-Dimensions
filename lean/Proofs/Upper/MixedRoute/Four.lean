import Proofs.Upper.MixedRoute.Cost
import Proofs.Upper.MixedScan.Theorem
import Proofs.Upper.MiddleList.Theorem
import Proofs.Upper.OuterMiddle.Theorem

/-! Close the local alternative for a final high interval by an
actual rank-four scan and restore the two thin sides on a report. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear Linear.Ordered Linear.Grouping

theorem last_interval : LastInterval := by
  obtain ⟨a,q,hscan⟩ := rank_four_scan
  obtain ⟨c,hc⟩ := outer_middle
  obtain ⟨b,hb⟩ := costs c q
  refine ⟨a,b,?_⟩
  intro d L U F H J hd hf he hh hj hr
  obtain ⟨divided,cut⟩ := hc (U := U) F H J hd hf he hr
  obtain ⟨hL,hN⟩ := basic_costs hb L U
  constructor
  · intro h
    exact lower_of_part (divided h) hh hL
      ((Nat.mul_le_mul_right _ (show 2 ≤ 3 by decide)).trans hN)
  intro A W V X h B s K hw hv ha hB hs hK
  obtain ⟨proper,full⟩ := cut A W V X h hw hv ha
  by_cases hm : cycleSpace A.core.graph = H
  · obtain ⟨l,T,hl,ht⟩ := (middle_list F A H L hf (ha.core_data hf he) he hm ha.nonempty).1
      L (local_bound hf)
    have offer := hscan F A T J W V H L L X h U hd le_rfl hl hf he hj hw hv ha ht hh.le
    rcases scanned F H J W V T offer hB hs hK with
      low | ⟨r,Z,_,hz,M,R,m,f,hrep,_,hu,hr',_,_⟩ | ready
    · exact .inl low
    · have replaced := full T Z m f hm hz ht hrep
      obtain ⟨_,hb₀,_,hb₁⟩ := hb d l L L 0 U M R (elementary q (L+X+U)) (L+X+U+K)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (elementary_mono q (by omega))
      exact .inr (.inl (lower_of_part replaced hh hb₀
        ((Nat.mul_le_mul_right _ (show 2*l+2 ≤ 2*l+3 by omega)).trans hb₁)))
    exact .inr (.inr ready)
  · exact .inr (.inl ((lower_of_part (proper hm) hh hL hN).mono (elementary_mono b (by omega))))

end VASS.Ordinary.Raw.Terminal.Mixed
