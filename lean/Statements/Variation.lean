import Statements.Factors

/-! Ordinary intervals without a profitable zero-stride return.
Control, price level and stride stock suffice to bound reward.
All prefix effects then give a reusable fixed-word port model. -/

namespace VASS.Ordinary.Raw.Reward

open Chain

variable {d : ℕ}

def Variation (w : List (Arc d)) (B : ℕ) :=
  ∀ u v, w = u ++ v → ∀ i, (effect u i).natAbs ≤ B

def VariationRule : Prop :=
  ∃ a, ∀ {d : ℕ} (J : Journey d) (π : Price d) (i j k : Fin d) (σ : ℤ) (L F : ℕ),
    d ≤ L → Served L J → Sector J π i j k σ F L →
    ¬ Repeatable (unpaid π J.graph) i k σ →
    let r := π.total J.start J.finish
    Variation J.word (elementary a L * (1+r) * (1+r+room J i j))

def FixedModel : Prop :=
  ∀ {d : ℕ} (J : Journey d) (N R : ℕ), 0 < N → d ≤ N →
    Run J.graph J.start J.word J.finish → Variation J.word (2^(R+N)) →
    ∃ A : Model d, A.Realizes J N R

def BothSmall (r w B _R : ℕ) := r < 2^(B+1) ∧ w < 2^(B+1)

def Unequal (r w B R : ℕ) :=
  (r < 2^(B+1) ∧ 2^R ≤ w) ∨ (2^R ≤ r ∧ w < 2^(B+1))

def UnequalImplication : Prop :=
  ∃ a e₀, ∀ e t, e₀ ≤ e → (FactorTest Unequal a e t ↔ GapPorts 3)

end VASS.Ordinary.Raw.Reward
