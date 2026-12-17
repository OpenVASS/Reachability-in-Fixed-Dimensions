import Statements.PowerCutoff

/-! CI Proposition 1. Separate the structural bound q from the
running numerical bound x. Each step can increase the structural
parameter and the number of subsidiary calls elementarily in q.
A subsidiary numerical argument may depend on previous answers. -/

namespace VASS.Ordinary.Travel.Pricing

namespace CI

structure Enough (a : ℕ) (f : ℕ → ℕ) : Prop where
  mono : Monotone f
  step : ∀ x, elementary a x ≤ f x

def ShortAt (d k q : ℕ) (f : ℕ → ℕ) :=
  ∀ x, q ≤ x → ∀ l L, l ≤ q → L ≤ x →
    ∃ B H, B ≤ f x ∧ H ≤ f x ∧ Shorten.Shortening d k l L B H

def PriceAt (d k q : ℕ) (f : ℕ → ℕ) :=
  ∀ x, q ≤ x → ∀ i j L, i ≤ q → j ≤ q → L ≤ x →
    ∃ C, C ≤ f x ∧ PricePlan d k i j L C

def PriceStep : Prop :=
  ∃ a, ∀ d k q, d ≤ q → ∀ f, Enough a f →
    ShortAt d k (elementary a q) f → PriceAt d k q (f^[elementary a q])

def ShortStep : Prop :=
  ∃ a, ∀ d k q, d ≤ q → ∀ f, Enough a f →
    PriceAt d k (elementary a q) f → ShortAt d (k+1) q (f^[elementary a q])

end CI

def PriceRecursion : Prop := CI.PriceStep → CI.ShortStep → UniformPlans

end VASS.Ordinary.Travel.Pricing
