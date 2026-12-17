import Statements.StockInduction

/-! Reduction of the half-index bounds to the two geometric
optimizations of HR §§3.1–3.2. These contain no selection
rules, witness bounds or inductive hypotheses. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def FromOptimization : Prop := Optimization → WordStep

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

namespace VASS.Ordinary

def EvenFromOptimization : Prop :=
  Raw.Terminal.Redemption.Plain.HR.Optimization →
    EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
