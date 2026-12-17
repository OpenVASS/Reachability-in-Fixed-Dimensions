import Proofs.Upper.MixedStart.Bound
import Proofs.Upper.MixedStart.Label
import Proofs.Upper.MixedLift.Initial
import Proofs.Upper.MixedRoute.Original
import Proofs.Upper.MixedTree.Edit

/-! Initialize all six-counter visits before the common call. The same
cap bounds the labelled tree, the entry data and the local graphs. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget Linear Linear.Ordered Linear.Grouping Bounds

variable {d L K a b : ℕ} {W : Journey d} {s : Chain d} {e : Entry}

theorem start_jobs : StartJobs := by
  obtain ⟨a,b,ho⟩ := originals
  obtain ⟨c,hc⟩ := start_size a
  refine ⟨a,b,c,?_⟩
  intro d L s hd hl hs hsize K e
  let U := L + L*Store.width (elementary a L)
  obtain ⟨hu,hb,he,ht⟩ := hc L
  have hL : L ≤ U := Nat.le_add_right ..
  have hU : U ≤ K := hu
  refine ⟨⟨hL.trans hU,hb,he,le_rfl⟩,?_⟩
  have mark (W : Journey d) (hw : Used W U) (h4 : 4 ≤ cycleRank W.graph)
      (h6 : cycleRank W.graph < 6) : ∃ j : Job d, j.visit = W ∧ j.Valid e b K :=
    mark_lower b (hw.enlarge hU) h4 h6 rfl
  have full (W : Journey d) (hw : Chain.Ready L (.visit W)) (hr : cycleRank W.graph = 6) :=
    mark_original (e := e) (K := K) (b := b) (L := U)
      (ho W L hl hw (hr.trans hd.symm)) (Nat.le_add_left ..)
  subst d
  obtain ⟨t,hv,hbound⟩ := Tree.from_initial (F := Job.visit)
    (Good := fun j => j.Valid e b K) le_rfl hL hs mark full
  refine ⟨t,⟨hv.valid.mono hU,hv.first,hv.last,hv.project,hv.good⟩,?_⟩
  exact hbound.trans ((Nat.mul_le_mul_left _ hsize).trans ht)

end VASS.Ordinary.Raw.Terminal.Mixed
