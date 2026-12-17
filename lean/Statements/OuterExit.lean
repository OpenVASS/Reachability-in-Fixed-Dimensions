import Statements.OuterDescent

/-! The local outcomes that drop a last interval to ordinary rank.
The product bound B is only needed on a reported middle. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Mixed

variable {d : ℕ}

def Last.Exit (z : Last d) (K U B : ℕ) :=
  let F := z.visit
  let H := cycleSpace F.graph
  ∃ J, Responsive J H ∧
    (Divided F J U ∨
      ∃ A : Middle d, ∃ W V X Y, W ⊆ J ∧ V ⊆ J ∧ A.Cut F W V X Y U ∧
        (cycleSpace A.core.graph ≠ H ∨
          ∃ l p R E M S, ∃ T : Track d l, ∃ I : Panel d l p, ∃ m g,
            cycleSpace A.core.graph = H ∧ I.stem.space = H ∧ l ≤ K+1 ∧
            T.Realizes F.graph A.first A.middle A.last H S ∧
            I.Reported T.history M R E m g ∧ productCost d l M R E S ≤ B))

def ExitLayer : Prop :=
  ∃ a, ∀ {d r P K n h q U B : ℕ} {G : List (Arc d)} {x y : Config d} {u : Tree d (Last d)},
    d ≤ K → Layer G x y r P K n h q u → (∀ z ∈ u.items, z.Exit K U B) →
    OrdinaryPart G x y r (K + elementary a (K+U) + B) (n+h*(2*(K+1)+2))

end VASS.Ordinary.Raw.Terminal.Outer
