import Proofs.Upper.Eight.Windows
import Proofs.Upper.ActualLedger.Theorem

/-! At width eight the only lower call is the established rank-five
one, so there is no induction hypothesis about smaller scans. -/

namespace VASS.Ordinary

open Budget Bounds Raw Raw.Terminal Raw.Terminal.Mixed

theorem eight_from_scan : EightFromScan := by
  intro paid
  obtain ⟨b,c,g,w⟩ := Pair.eight_windows paid
  obtain ⟨a,ha⟩ := Pair.window_pass b c g
  obtain ⟨z,hz⟩ := Pair.top_pass a
  obtain ⟨t,ht⟩ := Pair.lower_six
  have h : WitnessBound eightCase floorIndex := by
    apply Pair.from_chains z t
    intro d A hd
    refine ⟨d,width_cap A,?_⟩
    intro L s hs _
    unfold eightCase at hd
    rw [show floorIndex d = 4 by rw [hd]; rfl]
    exact hz 6 3 t (by decide) (ha true 6 3 (by decide) w) (ht t le_rfl) hd hs
  refine ⟨h,h.search ?_⟩
  intro d A hd
  have := A.width_le
  unfold eightCase at hd
  unfold floorIndex
  omega

theorem eight_from_payment (h : Outer.HardPayment 8 3) : EightUpper :=
  eight_from_scan (Outer.paid_scan h)

end VASS.Ordinary
