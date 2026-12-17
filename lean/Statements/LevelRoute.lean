import Statements.RankStep
import Statements.FaceBound

/-! At an original visit use a uniformly bounded representative of its
entrance modulo the cycle space of the original graph. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear.Grouping

def OnPlane {d : ℕ} (H : Space d) (L : ℕ) : Chain d → Prop
  | .visit W => cycleSpace W.graph ≤ H ∧ Level H L W.start.stock
  | .bridge _ _ => True
  | .join s t => OnPlane H L s ∧ OnPlane H L t

def LevelRoute : Prop :=
  ∃ c, ∀ {d : ℕ} (A : Instance d) (H : Space d), cycleSpace A.graph ≤ H →
    Reachable A → ∃ s : Chain d, s.Problem (elementary c A.size) ∧
      s.Represents A.graph A.source A.target ∧ OnPlane H (elementary c A.size) s

end VASS.Ordinary.Raw.Terminal
