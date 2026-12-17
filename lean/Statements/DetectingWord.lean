import Statements.DetectingStep

/-! Uniform cost of RD §3. The first call uses an injective
projection, so its test count is elementary in dimension and
alphabet width. Internal calls can use the inherited rules. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

namespace RD

def DetectingPrices : Prop :=
  (∀ g, ∃ h, ∀ d P, testsAt d P g d ≤ elementary h (d+P)) ∧
  (∀ f, ∃ z, ∀ d P L t, d ≤ L → P ≤ L →
    sites d P L ^ d * selectionCost f 3 1 (L+t) ≤ selectionCost z 3 1 (L+t))

def DetectingWord : Prop :=
  ∀ s, ∃ g, ∀ e u, ∃ f, ∀ r c, 3 ≤ r →
    Joint e c (r-1) → LongAt After r c u s → LongAt Critical r c f g

end RD

def JointRules : Prop := ∃ e c, ∀ j, 2 ≤ j → Joint e c j

def LongFromRules : Prop := JointRules → LongWord

end VASS.Ordinary.Raw.Terminal.Redemption.Plain

namespace VASS.Ordinary

def EvenFromRules : Prop :=
  Raw.Terminal.Redemption.Plain.JointRules → EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
