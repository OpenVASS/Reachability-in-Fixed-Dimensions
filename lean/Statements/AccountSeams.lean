import Statements.CommonPrices

/-! WA B.1 and E.2. Transfer a list of prices and stocks to
matching cuts. Stock vanishes wherever prices jump, and the
change in the accounting is covered by the seam charges. -/

namespace VASS.Linear.Timeline

open Finset

variable {I K : Type} {F W : Account I} {t h : ℕ} {i : I} {y : I → ℝ}
    {date : K → ℕ} {c : K → I → ℝ} {x : K → ℝ}

structure Account.Ordered (F : Account I) (h : ℕ) : Prop where
  left : ∀ t < h, 0 ≤ F.input t
  right : ∀ t < h, 0 ≤ F.output t
  rate : ∀ t, t+1 < h → F.rate t ≤ F.rate (t+1)

def Account.Capped (F : Account I) (h : ℕ) (y : I → ℝ) :=
  ∀ t < h, F.input t ≤ y ∧ F.output t ≤ y

structure Account.Joined (W F : Account I) (h : ℕ) : Prop extends W.Ordered h where
  same : W.rate = F.rate
  first : W.input 0 = F.input 0
  matchStock : ∀ t, t+1 < h → W.output t = W.input (t+1)
  jump : ∀ t, t+1 < h → ∀ i, W.rate t i ≠ W.rate (t+1) i → W.output t i = 0
  ceiling : ∀ y, F.Capped h y → W.Capped h y
  discrepancy : ∀ i,
    (∑ t ∈ range h, |W.output t i - W.input t i - (F.output t i - F.input t i)|) ≤
      ∑ t ∈ range (h-1), F.seam t i

def AccountSeams : Prop :=
  ∀ {I : Type} (F : Account I) (h : ℕ), 0 < h → F.Ordered h → ∃ W : Account I, W.Joined F h

end VASS.Linear.Timeline
