import Proofs.Upper.FLOptions.Failed
import Proofs.Upper.FLPhysical.Geometry
import Proofs.Upper.FLScaling.Parameters

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Travel.Pricing Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain

theorem forced_lows_of_plans (hh : ArbitraryHigh) (plans : UniformPlans) : ForcedLows := by
  obtain ⟨c,hc,params⟩ := uniform_parameters plans
  refine ⟨c,hc,?_⟩
  intro d n P D m S V T R x s a b hd hP hv hg hshort hker ho hR he hp hs hab hsep _ hm
  obtain ⟨C,plan,H⟩ := params d P D hd hP
  let A := Shift.cost d D 1 + 2
  let K := PriceRecords.peakCoeff d (querySize d P D) A C
  let N := stretchBound d A K d
  have hM : N + 3 ≤ selectionCost c 3 1 D :=
    (Nat.add_le_add_right (Nat.le_add_left N _) 3).trans H
  obtain ⟨u,b₀,hu,hb⟩ := physical_geometry hker hR he hv ho hp (Nat.le_add_right _ 2)
  obtain ⟨J,fi,⟨w⟩⟩ := original_words hv hshort T
  exact forced_lows_of_peaks (K := K) (A := A) (Nat.le_add_left 2 _) hM hv hR hp hs
    hb hab hsep hm (w.failed_peak_bound hh plan hv hg ho hu hp hR hs rfl H)

end VASS.Ordinary.Raw.Terminal.Redemption.FL
