import Statements.MixedLift
import Statements.MixedTask

/-! Initial labels for an entire six-counter chain. The entry cap bounds
the resulting tree as well as the data at each initial job. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

def StartJobs : Prop :=
  ∃ a b c, ∀ {d L : ℕ} {s : Chain d},
    d = 6 → d ≤ L → Chain.Ready L s → s.size ≤ L →
    let K := elementary c L
    let e : Entry := ⟨L,elementary a L,K⟩
    e.Fits K ∧ ∃ t, Tree.Lift Job.visit (fun j => j.Valid e b K) K s t ∧
      (t.body Job.visit).size ≤ K

end VASS.Ordinary.Raw.Terminal.Mixed
