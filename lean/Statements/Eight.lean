import Statements.WindowPass
import Statements.PaidScan

/-! The unrestricted eight-counter target. Only the long framed
case of the scan uses an additional hypothesis. -/

namespace VASS.Ordinary

def eightCase (d : ℕ) (_ : Instance d) := d = 8

def EightUpper : Prop :=
  WitnessBound eightCase floorIndex ∧ SearchBound eightCase floorIndex

def EightFromScan : Prop :=
  Raw.Terminal.Outer.PaidScan 8 3 → EightUpper

end VASS.Ordinary
