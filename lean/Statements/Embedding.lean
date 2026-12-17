import Statements.Ordinary
import Statements.Hardness
import Statements.Transducer

/-! The signed coordinate updates of the lower bound, regarded as
ordinary integer vectors in the upper-bound model. -/

namespace VASS

variable {d : ℕ}

def UnitOp.change : UnitOp (Fin d) → Fin d → ℤ
  | .inc i, j => if j = i then 1 else 0
  | .dec i, j => if j = i then -1 else 0

def Edge.arc (e : Edge (Fin d)) : Ordinary.Arc d :=
  ⟨e.src.number,e.dst.number,e.op.change⟩

def ordinaryInstance (G : Graph (Fin d)) : Ordinary.Instance d :=
  ⟨⟨State.entry.number,fun _ => 0⟩,⟨State.exit.number,fun _ => 0⟩,G.map Edge.arc⟩

def OrdinaryLowerBound : Prop :=
  ∀ d : ℕ, 6 ≤ d → ∀ L, TapeTime (d/2) L → ∃ G : Word → Graph (Fin d),
    PredecessorTime (d/2) (fun w => serialize (G w)) ∧
    ∀ w, L w ↔ Ordinary.Reachable (ordinaryInstance (G w))

def OrdinaryTransducerLowerBound : Prop :=
  ∀ d : ℕ, 6 ≤ d → ∀ L, TapeTime (d/2) L → ∃ G : Word → Graph (Fin d),
    ReductionTime (d/2) (fun w => edgeWord (G w)) ∧
    ∀ w, L w ↔ Ordinary.Reachable (ordinaryInstance (G w))

end VASS
