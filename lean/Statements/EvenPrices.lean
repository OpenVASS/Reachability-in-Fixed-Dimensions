import Statements.ExceptionalRepair
import Statements.EvenOptimization

/-! The two geometric inputs left after HR §3.2.
Neither statement assumes a bound on a VASS run. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def CreditFromPrices : Prop := IntervalPrices → FL.ForcedLows → CreditOptimization

def GeometricOptimization : Prop := IntervalPrices → FL.ForcedLows → Optimization

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

namespace VASS.Ordinary

open Raw.Terminal.Redemption

def EvenFromPrices : Prop :=
  Plain.HR.IntervalPrices → FL.ForcedLows → EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
