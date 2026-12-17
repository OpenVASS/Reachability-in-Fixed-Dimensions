import Statements.OuterLayer

/-! From a successful first price to the last rank and the ordinary
subproblem. The number of marked children depends on the entry bound. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Mixed

variable {d : ℕ}

def FirstDrop (F : Journey d) (r P K : ℕ) :=
  (∃ Z H, Refines Z F ∧ Framed Z H K ∧ dimension H = r+1 ∧ Positive H ∧ LocalBound Z P) ∨
  ∃ u, Layer F.graph F.start F.finish r P K 1 1 0 u

def PositiveDrop : Prop :=
  ∃ a b c, ∀ {d r L P U : ℕ} (F : Journey d) (H : Space d) (J : Finset (Fin d)),
    dimension H = r+1 → d ≤ L → Framed F H L → Positive H →
    LocalBound F P → Responsive J H →
    (Divided F J U → ∃ u, Layer F.graph F.start F.finish r P (elementary a (L+U)) 2 2 0 u) ∧
    ∀ (A : Middle d) (W V : Finset (Fin d)) (X Y : ℕ),
      W ⊆ J → V ⊆ J → A.Cut F W V X Y U →
      (cycleSpace A.core.graph ≠ H →
        let K := L + elementary b (L+U)
        (∃ u, Layer F.graph F.start F.finish r P K 3 2 0 u) ∨
        ∃ u, Layer F.graph F.start F.finish r P K 3 3 1 u ∧ u.weight Last.unknown = 1) ∧
      ∀ {l q M R E : ℕ} (T : Track d l) (I : Panel d l q)
        (m : Fin l → Fin q → ℕ) (g : Fin l → Row d),
        cycleSpace A.core.graph = H → I.stem.space = H → l ≤ L+1 →
        T.Realizes F.graph A.first A.middle A.last H P →
        I.Reported T.history M R E m g →
        let Q := cost d L P (L+F.graph.length*P) (price d l M R E P)
        ∃ u, Layer F.graph F.start F.finish r P (Q+elementary c (L+U))
          (2*(L+1)+2) (branches d P) 0 u

def RestoreLayer : Prop :=
  ∀ {d r P K M n h q l : ℕ} {G : List (Arc d)} {x y : Config d} {u : Tree d (Last d)},
    Layer G x y r P K n h q u → K ≤ M →
    (∀ z ∈ u.items, OrdinaryPart z.visit.graph z.visit.start z.visit.finish r M l) →
    OrdinaryPart G x y r M (n+h*l)

end VASS.Ordinary.Raw.Terminal.Outer
