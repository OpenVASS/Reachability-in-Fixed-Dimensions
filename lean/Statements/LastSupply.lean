import Statements.ThinBranches
import Statements.FiveInterval

/-! The information carried to the second rank after a division,
a proper middle, or a reported price. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Linear Linear.Ordered Linear.Grouping

variable {d : ℕ}

def TrimAt (r : ℕ) (F : Journey d) (P N : ℕ) :=
  ∃ s : Chain d, Outer.LastReady r P N s ∧ s.Represents F.graph F.start F.finish ∧
    Chain.above r s ≤ quota d P ∧ s.size ≤ N

def ReleaseUpper : Prop :=
  ∃ b, ∀ {d r L U P : ℕ} (F : Journey d) (H : Space d) (J : Finset (Fin d)),
    d ≤ L → P ≤ L → Used F L → cycleSpace F.graph ≤ H → dimension H = r+1 → Responsive J H →
    LocalBound F P → (Chain.Ready P (.visit F) ∨ Framed F H L ∧ Positive H) →
    (Divided F J U → TrimAt r F P (elementary b (L+U))) ∧
    ∀ (A : Middle d) (W V : Finset (Fin d)) (X h : ℕ),
      W ⊆ J → V ⊆ J → A.Cut F W V X h U →
      (cycleSpace A.core.graph ≠ H → TrimAt r F P (elementary b (L+U))) ∧
      ∀ {l E s K : ℕ} (T : Track d l),
        cycleSpace A.core.graph = H → l ≤ L+1 → l ≤ F.graph.length+1 →
        T.Realizes F.graph A.first A.middle A.last H P → Charge F H T E s K →
        TrimAt r F P (elementary b (L+U+K+E))

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
