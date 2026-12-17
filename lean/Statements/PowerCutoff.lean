import Statements.PricePlan

/-! CI Lemma 2. A common bound on the prepared constants suffices
for a polynomial cutoff on the original lengths and bases. The
precision denominator appears in the degree. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten

variable {d k i j n o p L B C D E M H R q r a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}

structure PowerData (S : Shorten.Setup) (d n C : ℕ) : Prop where
  large : 4 ≤ C
  slots : n ≤ C
  rows : S.rows ≤ C
  input : S.input ≤ C
  coeff : S.coeff ≤ C
  ends : ∀ i, i < n → 2 * endSize d S.input S.input (S.height i) + 1 ≤ C

def PowerCutoff : Prop :=
  ∀ (S : Shorten.Setup) (d n C E M : ℕ), PowerData S d n C →
    S.Tests d n E M (rayLimit n S.rows S.input M S.coeff E) (pricePower C E M)

end VASS.Ordinary.Travel.Pricing
