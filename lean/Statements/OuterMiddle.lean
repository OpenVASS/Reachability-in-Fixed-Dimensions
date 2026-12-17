import Statements.OuterGroups

/-! Reducing an interval to ordinary components with a strict
rank drop. The entry level in the given space can be unknown. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

namespace Outer

variable {d : ℕ}

/-- Every visit in the output is already strongly connected.
The last parameter counts pieces before the component splits. -/
def OrdinaryPart (G : List (Arc d)) (x y : Config d) (r K n : ℕ) :=
  ∃ s : Chain d, Chain.Ready K s ∧ s.Represents G x y ∧
    above r s = 0 ∧ s.size ≤ n * (2*K+1)

def productCost (d l M R E P : ℕ) :=
  2^M + 2^M * Store.width (price d l M R E P)

end Outer

def OuterMiddle : Prop :=
  ∃ a, ∀ {d L U : ℕ} (F : Journey d) (H : Space d) (J : Finset (Fin d)),
    d ≤ L → Used F L → cycleSpace F.graph ≤ H → Responsive J H →
    let K := L + elementary a (L+U)
    (Divided F J U → Outer.OrdinaryPart F.graph F.start F.finish (dimension H) K 2) ∧
    ∀ (A : Middle d) (W V : Finset (Fin d)) (X Y : ℕ),
      W ⊆ J → V ⊆ J → A.Cut F W V X Y U →
      (cycleSpace A.core.graph ≠ H →
        Outer.OrdinaryPart F.graph F.start F.finish (dimension H) K 3) ∧
      ∀ {l r P M R E : ℕ} (T : Track d l) (I : Panel d l r)
        (m : Fin l → Fin r → ℕ) (g : Fin l → Row d),
        cycleSpace A.core.graph = H → I.stem.space = H →
        T.Realizes F.graph A.first A.middle A.last H P →
        I.Reported T.history M R E m g →
        Outer.OrdinaryPart F.graph F.start F.finish (dimension H)
          (K + Outer.productCost d l M R E P) (2*l+2)

end VASS.Ordinary.Raw.Terminal
