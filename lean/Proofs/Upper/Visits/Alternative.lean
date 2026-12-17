import Proofs.Upper.Visits.Fits
import Proofs.Upper.Visits.Internal
import Proofs.Upper.Visits.Prefix
import Proofs.Upper.Ordered.Report

namespace VASS.Linear.Ordered.Visits

variable {X J T : Type} {d s c M : ℕ} {V : Visits X J T d s c}
    [Fintype X] {w : X → ℝ} {n : Fin s → Fin c → ℝ} {z : Fin (s+1) → Stock d} {R : ℝ}

theorem Design.tests (h : V.Design w n z R) (hv : V.Valid M) (hi : V.Initialized)
    (hs : V.Separated w R) :
    Tests V.equations V.outputs (pack w n z) (V.interval n z) V.frame (allowance d s M R) :=
  { copies := h.counts
    stocks := fun k => h.stocks k.castSucc
    defect := exception hv hi
    count := counts_probe hv
    internal := fun _ _ => internal_probe
    entry := h.entry hv hs
    load := h.load hv
    change := fun _ _ => h.change }

theorem visit_alternative : VisitAlternative := by
  intro X J T _ _ _ d s c V M w n z R hv hi hs h
  exact alternative V.equations V.outputs (pack w n z) (V.interval n z)
    V.frame M R (allowance d s M R) hv.positive hv.eq_fit hv.out_fit hv.frame_fit
    h.nonneg (h.nonneg.trans (le_allowance _ _ _ h.nonneg)) h.approximate (h.tests hv hi hs)

end VASS.Linear.Ordered.Visits
