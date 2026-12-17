import Statements.PortTest

/-! Composition at exact intermediate stocks. There are no size
assumptions on the original stocks or on the executed word. -/

namespace VASS.Ordinary.Raw.Chain

def PortJoin : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (x y z : Config d) (u v : List (Arc d)) (D E : ℕ),
    HasPorts ⟨G,u,x,y⟩ D → HasPorts ⟨G,v,y,z⟩ E →
    HasPorts ⟨G,u++v,x,z⟩ (D+E+1)

def GeneralTest (k : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
    Run J.graph J.start J.word J.finish → cycleRank J.graph ≤ k →
    HasPorts J (elementary c L)

def SupportRemoval : Prop :=
  ∀ k, PortTest k ↔ GeneralTest k

end VASS.Ordinary.Raw.Chain
