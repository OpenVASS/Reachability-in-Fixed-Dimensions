import Statements.Room

/-! A reduction to intervals in which at least one factor is small.
The cost and the stock range may both be small. The model must
allow simultaneous changes of the endpoint stocks. -/

namespace VASS.Ordinary.Raw.Reward

open Chain

def SmallFactor (r w B R : ℕ) :=
  (r < 2^(B+1) ∧ w < 2^(B+1)) ∨
  (r < 2^(B+1) ∧ 2^R ≤ w) ∨
  (2^R ≤ r ∧ w < 2^(B+1))

def FactorTest (P : ℕ → ℕ → ℕ → ℕ → Prop) (a e t : ℕ) :=
  ∃ b, ∀ {d : ℕ} (J : Journey d) (L : ℕ) (π : Price d) (i j k : Fin d) (σ : ℤ),
    0 < L → d ≤ L → Served L J → cycleRank J.graph = 3 → Separated J.graph →
    Residual J (elementary t L) → Sector J π i j k σ (elementary e L) (elementary a L) →
    Distant (unpaid π J.graph) i k σ (elementary a L) →
    let D := elementary b L
    let r := π.total J.start J.finish
    ∃ g : Finset ℕ, g.card ≤ D ∧ ∀ B R, 2 ≤ B → D ≤ B → B^D ≤ R →
      Avoids g B R → D*R ≤ r → P r (room J i j) B R →
      ∃ A : Model d, A.Realizes J (B^D) R

def FactorImplication : Prop :=
  ∃ a e₀, ∀ e t, e₀ ≤ e → (FactorTest SmallFactor a e t ↔ GapPorts 3)

end VASS.Ordinary.Raw.Reward
