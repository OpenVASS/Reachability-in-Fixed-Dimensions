import Statements.SignedSubstitutes
import Statements.DatedPrices

/-! Convert the dual prices of the signed job to physical
rates and a nonnegative fee offset. One set of rates works
for every discount of the original plan. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Travel.Pricing Linear Linear.Ordered Linear.Ledger Linear.Timeline Retain Matrix

variable {d n P : ℕ}

def PricesAt (T : Finset (Fin d)) (x : Stock d) (f : Fin n → Stock d)
    (p : ℕ → Stock d) (δ : ℝ) :=
  Monotone p ∧ (∀ t i, i ∉ T → p t i = p (t+1) i) ∧
    ∀ t, t+1 < n → ∀ i ∈ T, p t i ≠ p (t+1) i →
      (x+((List.ofFn f).take (t+1)).sum) i ≤ δ

noncomputable def pricedTerm (O : Finset (Fin d)) (C : Pricing.Query (d+1) (Tests d P))
    (p : Stock d) (σ : ℝ) : Pricing.Term (d+1) (Fin d) (Tests d P) :=
  ⟨C,axes O,p,σ⟩

def SignedQuote : Prop :=
  ∀ {d n P D L N : ℕ} {K : Type} [Fintype K]
    (S : Positions d n P) (O T : Finset (Fin d)) (x : Stock d)
    (t : K → Fin n) (w : K → List (Arc d)) (μ : K → ℝ) (f : Fin n → Stock d)
    (C : K → Pricing.Query (d+1) (Tests d P)) (B δ : ℝ),
    let v := fun k => option S O T (t k) (w k)
    let A := problem S D O T x
    T ⊆ O → 0 < B → Plan A v μ → Realizes S D O T x v μ t w f →
    (∀ k, Coded S D L O (t k) (w k) (C k)) →
    (∀ {H : Type} [Fintype H] (y : H → Timeline.Step n (Fin d) (Charges d P)),
      (∀ j, A.legal (y j)) → ∃ Q : Quote (Fin d) (Charges d P),
        (∀ j, Q.profit (y j) ≤ 2*B*(y j).cost) ∧
          Q.jumps A v μ ≤ δ ∧ Q.Weighted v μ B δ) →
    ∃ (p : ℕ → Stock d) (σ : K → ℝ),
      let terms := fun k => pricedTerm O (C k) (p (t k)) (σ k)
      PricesAt T x f p δ ∧ (∀ k, (terms k).Ready L N 1) ∧
      ∀ ν : K → ℝ, 0 ≤ ν → ν ≤ μ →
        3/8 * (∑ k, ν k * (w k).length) ≤ -(ν ⬝ᵥ Shorten.costs terms) + δ^2

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
