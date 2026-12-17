import Statements.Peel

/-! Entering the short loop from a prepared port. The same access
works for all multiplicities respecting the loss condition. -/

namespace VASS.Ordinary.Raw.Reward

def ReachLoop : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L D p : ℕ) (w : List (Arc d)),
    d ≤ L → Served L J → Walk J.graph p w p → w ≠ [] → w.length ≤ L →
    let B := elementary c (L+D)
    ShallowAt J B ∨ ∃ u, Walk J.graph J.start.pc u J.start.pc ∧ u.length ≤ B ∧
      ∀ P X, B ≤ X → Keeps J.start J.finish (effect w) P X →
        ∃ a : Config d, a.pc = J.start.pc ∧ Flat J.graph J.start a B ∧
          (∀ l, 8*(effect u l).natAbs ≤ X) ∧
          (∀ l, min D (J.start.stock l) ≤ a.stock l) ∧
          (∀ l, effect w l < 0 → 0 < P → X ≤ a.stock l) ∧
          ∀ l, (a.stock l : ℤ) = J.start.stock l + effect u l + (P : ℤ)*effect w l

end VASS.Ordinary.Raw.Reward
