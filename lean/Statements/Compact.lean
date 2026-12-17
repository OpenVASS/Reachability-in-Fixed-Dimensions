import Statements.LineBound
import Statements.Variation

/-! Gap models with separate allowances for the number of variables
and for the sizes of the unary graphs. The input and output controls
are fixed even when the two stock vectors change. -/

namespace VASS.Ordinary.Raw

open Chain

variable {d : ℕ}

def Compact (G : List (Arc d)) (x y : Config d) (N R : ℕ) :=
  ∃ A : Model d, A.Realizes ⟨G,[],x,y⟩ N R

def CompactLine : Prop :=
  ∀ {d : ℕ} (G w : List (Arc d)) (x y : Config d) (L N R : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleRank G ≤ 1 → Run G x w y →
    0 < N → d ≤ N →
    let M := Line.lineSize L
    1+2*M+2*M*M ≤ 2^N → Compact G x y N R

end VASS.Ordinary.Raw
