import Statements.FrameStore

/-! Keeping unused edges in an exact store. A covering walk suffices
when every possible path respects the floors on inactive rows. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping

namespace Private

variable {d : ℕ}

def Covered (G : List (Arc d)) (p : ℕ) :=
  ∃ w q, Walk G p w q ∧ G ⊆ w

end Private

def RouteOffsets : Prop :=
  ∀ {d L : ℕ} (F : Journey d), F.graph.length ≤ L → BoundUpdates F.graph L →
    Run F.graph F.start F.word F.finish → Private.Covered F.graph F.start.pc →
    (∀ i, (∀ v ∈ cycleSpace F.graph, v i = 0) → Floor F.graph F.start i) →
    Used F L

end VASS.Ordinary.Raw.Terminal.Outer
