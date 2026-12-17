import Statements.ReachLoop

/-! The short-loop branch in the joint rank-three base for the
even-dimensional upper bound. Only the distant-pair test remains
for this particular base. -/

namespace VASS.Ordinary.Raw.Reward

open Chain

def ShortRule : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (π : Price d) (i j k : Fin d) (σ : ℤ) (L F : ℕ),
    0 < L → d ≤ L → Served L J → Sector J π i j k σ F L →
    Short (unpaid π J.graph) i k σ L →
    let B := elementary c L
    ShallowAt J B ∨ π.LargeCase J B B

def ShortTest : Prop := ∀ a e t, BranchTest Short a e t

def DistantImplication : Prop :=
  ∃ a e₀, ∀ e t, e₀ ≤ e → (BranchTest Distant a e t ↔ GapPorts 3)

end VASS.Ordinary.Raw.Reward
