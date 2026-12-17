import Statements.SignedQuote

/-! The signed price calculation with the approximation
tolerance and power function fixed before the plan. The size
argument of the power function can use the entire chosen word. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Travel.Pricing Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix

variable {d n P D L : ℕ} {K : Type}

structure Schedule (S : Positions d n P) (D L : ℕ) (O T : Finset (Fin d))
    (x : Stock d) (s : ℝ) (power : ℕ → ℕ) (K : Type) [Fintype K] where
  date : K → Fin n
  word : K → List (Arc d)
  weight : K → ℝ
  moves : Fin n → Stock d
  rate : ℕ → Stock d
  offset : K → ℝ
  query : K → Pricing.Query (d+1) (Tests d P)
  size : ℕ
  tol : ℝ
  positive : 0 < tol
  error : tol^2 ≤ s
  jumps : ((n:ℝ)+1)*tol ≤ s
  nonneg : 0 ≤ weight
  actual : Realizes S D O T x (fun k => option S O T (date k) (word k)) weight date word moves
  priced : PricesAt T x moves rate tol
  encoded : ∀ k, Coded S D L O (date k) (word k) (query k)
  small : ∀ k, (query k).Small size
  test : ∀ k, (pricedTerm O (query k) (rate (date k)) (offset k)).Ready L (power size) 1
  gain : ∀ ν : K → ℝ, 0 ≤ ν → ν ≤ weight →
    3/8 * (∑ k, ν k * (word k).length) ≤
      -(ν ⬝ᵥ Shorten.costs (fun k => pricedTerm O (query k) (rate (date k)) (offset k))) + tol^2

def SchedulesAt (d P D L : ℕ) :=
  ∀ {n : ℕ} (S : Positions d n P) (O T : Finset (Fin d)) (x : Stock d) (s : ℝ)
    (power : ℕ → ℕ), T ⊆ O → S.Valid → BoundUpdates S.graph D → FL.ShortOffers S D →
    Ledger.Paid T x (List.ofFn S.old) → 0 < s →
    ∃ (K : Type) (fi : Fintype K), Nonempty (@Schedule d n P S D L O T x s power K fi)

def PriceSchedules : Prop :=
  ∃ c, ∀ d P D, d ≤ D → P ≤ D+1 →
    ∃ L ≤ elementary c (D+1), 1 ≤ L ∧ d+1 ≤ L ∧ Fintype.card (Tests d P) ≤ L ∧
      SchedulesAt d P D L

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
