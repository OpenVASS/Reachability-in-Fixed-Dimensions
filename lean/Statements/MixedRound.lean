import Statements.MixedTask

/-! One application of the simultaneous scans and the common call.
The iteration count uses an upper bound on the number of outstanding
visits. The starting value can grow between rounds. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

def RoundStep : Prop :=
  ∀ b, ∃ a u v, ∀ {d h r L : ℕ} {I : Type} [Fintype I]
    (A : Head.Series d h) (F : I → Journey d) (j : Fin h → Job d) (e : Entry),
    Gaps A F L → h ≤ r → e.Fits L →
    (∀ i, A.slot i = (j i).visit) → (∀ i, (j i).Valid e b L) →
    let N := (elementary a)^[elementary v (d+r)] L
    let Q := elementary u N
    L ≤ Q ∧ (A.chain.Closed Q ∨ ∃ i, (j i).Event e L Q)

end VASS.Ordinary.Raw.Terminal.Mixed
