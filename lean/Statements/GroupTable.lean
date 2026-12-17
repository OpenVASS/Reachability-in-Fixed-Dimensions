import Statements.PriceRecursion

/-! WA D.3–D.6 and CI §4. One shortening call for each possible
number of permanent conversions. The input to later calls can use
the earlier heights, while the number of rows stays fixed. -/

namespace VASS.Ordinary.Travel.Pricing.CI

structure Table (d k j l L n z : ℕ) (G T V : ℕ → ℕ) : Prop where
  shorten : ∀ i, i ≤ n → Shorten.Shortening d k l ((G i+1)*L) (T i) (V i)
  removal : ∀ i, i ≤ n → (G i+1)*T i ≤ z
  ends : ∀ i, i ≤ n → 2*endSize d L L (V i)+1 ≤ z
  mono : ∀ i, i < n → G i ≤ G (i+1)
  advance : ∀ i, i < n → lowSize d L (V i) j ≤ G (i+1)

def GroupTable : Prop :=
  ∃ a, ∀ d k q x j l L n, d ≤ q → q ≤ x → j ≤ q → l ≤ q → L ≤ x →
    ∀ f, Enough a f → ShortAt d k q f →
      ∃ G T V, Table d k j l L n (f^[3*(n+1)] x) G T V

end VASS.Ordinary.Travel.Pricing.CI
