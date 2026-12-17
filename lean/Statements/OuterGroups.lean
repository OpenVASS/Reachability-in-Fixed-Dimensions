import Statements.CatalogueRescan
import Statements.Reported

/-! Outer descent at a positive interval with a reported price.
Count visits of the next rank separately from all lower visits and
bridges. The former bound uses the entering catalogue. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

namespace Outer

variable {d : ℕ}

/-- A visit remains a single object until it drops two ranks or is
processed as a framed interval. It need not be strongly connected. -/
def Ready (H : Space d) (K : ℕ) : Chain d → Prop
  | .visit Z => Used Z K ∧ cycleSpace Z.graph ≤ H ∧
      (cycleRank Z.graph + 2 ≤ dimension H ∨
        ∃ V, V ≤ H ∧ dimension V + 1 = dimension H ∧ Framed Z V K)
  | .bridge x y => ∀ i, ((y i : ℤ) - x i).natAbs ≤ K
  | .join s t => s.last = t.first ∧ Ready H K s ∧ Ready H K t

structure Replacement (G : List (Arc d)) (x y : Config d) (H : Space d) (K n h : ℕ)
    (s : Chain d) : Prop where
  ready : Ready H K s
  represents : s.Represents G x y
  leaves : s.size ≤ n
  high : above (dimension H - 1) s ≤ h

def input (d L P U : ℕ) := L + U + minorSize d (P*P)

def radius (d P U B : ℕ) := readingSize d (P*P) (minorSize d (P*P)) U B

def cost (d L P U B : ℕ) :=
  P + P * Store.width (Journey.capacity d (P*P) U B) ^ d +
    frameSize d (input d L P U) (radius d P U B)

def price (d l M R E P : ℕ) := Lineup.priceLimit M + Panel.boxSize d l M R E P

end Outer

def OuterGroups : Prop :=
  ∃ a, ∀ {d l r L P U X Y M R E : ℕ} (F : Journey d) (A : Middle d)
    (J W V : Finset (Fin d)) (T : Track d l) (I : Panel d l r)
    (m : Fin l → Fin r → ℕ) (g : Fin l → Row d)
    (C : Finset (Stock d)) (D : ℕ → Finset (Space d)),
    let H := I.stem.space
    let B := Outer.price d l M R E P
    let Q := Outer.cost d L P (L + F.graph.length*P) B
    SpanCatalogue d P C D → LocalBound F P → Framed F H L → Positive H →
    d ≤ L → Responsive J H → W ⊆ J → V ⊆ J → A.Cut F W V X Y U →
    cycleSpace A.core.graph = H → l ≤ L+1 →
    T.Realizes F.graph A.first A.middle A.last H P → I.Reported T.history M R E m g →
    (∃ s, Outer.Replacement F.graph A.first A.last H Q (2*l)
      (C.card.choose (dimension H - 1) + 2) s) ∧
    ∃ s, Outer.Replacement F.graph F.start F.finish H (Q + elementary a (L+U))
      (2*(L+1)+2) (C.card.choose (dimension H - 1) + 4) s

end VASS.Ordinary.Raw.Terminal
