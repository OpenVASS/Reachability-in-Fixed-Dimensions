import Statements.Pointed

/-! When the two unfunded stocks are small they can be stored,
even if the price and the displacement are arbitrarily large.
The remaining ordinary test concerns a small price and large stocks. -/

namespace VASS.Ordinary.Raw.Reward

open Chain

def NarrowRange (_r w B _R : ℕ) := w < 2^(B+1)

def WideRange (r w B R : ℕ) := r < 2^(B+1) ∧ 2^R ≤ w

def NarrowTest : Prop := ∀ a e t, FactorTest NarrowRange a e t

def WideImplication : Prop :=
  ∃ a e₀, ∀ e t, e₀ ≤ e → (FactorTest WideRange a e t ↔ GapPorts 3)

end VASS.Ordinary.Raw.Reward
