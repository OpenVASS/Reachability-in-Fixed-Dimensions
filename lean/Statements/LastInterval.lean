import Statements.MixedOffers
import Statements.OuterMiddle

/-! A four-dimensional common space. Its affine level need
not be known. The new ordinary visits all have rank at most three. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Linear Linear.Ordered Linear.Grouping

noncomputable section

variable {d : ℕ}

def Lower (F : Journey d) (N : ℕ) :=
  ∃ s : Chain d, Chain.Ready N s ∧ s.Represents F.graph F.start F.finish ∧
    Chain.above 4 s = 0 ∧ s.size ≤ N

/-- The bound on the sites uses the bottom X. The cost of a
replacement can also use the ceiling U and the terminal estimate K. -/
def LastInterval : Prop :=
  ∃ a b, ∀ {d L U : ℕ} (F : Journey d) (H : Space d) (J : Finset (Fin d)),
    d ≤ L → Used F L → cycleSpace F.graph ≤ H → dimension H = 4 →
    Supported J H → Responsive J H →
    (Divided F J U → Lower F (elementary b (L+U))) ∧
    ∀ (A : Middle d) (W V : Finset (Fin d)) (X h B s K : ℕ),
      W ⊆ J → V ⊆ J → A.Cut F W V X h U →
      elementary a (L+X) ≤ B → B ≤ s → K ≤ h →
      Low F J W V K ∨ Lower F (elementary b (L+X+U+K)) ∨ Provides F B s K

end
end VASS.Ordinary.Raw.Terminal.Mixed
