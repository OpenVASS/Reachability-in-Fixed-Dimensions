import Statements.SpanCatalogue
import Statements.ScannedPanel

/-! Reuse the entering catalogue on any later subgraph. The actual
columns defining the period, with their visit indices, give the basis.
No affine level is required for this choice. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r h : ℕ}

def Spine.selected (B : Spine d l r) (c : Fin h → Fin l × Fin r) (i : Fin h) :=
  liftRow (effect (B.cycle (c i).1 (c i).2))

def CatalogueBasis (C : Finset (Stock d)) (T : Track d l) (B : Spine d l r) (D : ℕ) : Prop :=
  ∃ (h : ℕ) (a : Fin h → Fin d) (c : Fin h → Fin l × Fin r),
    h = dimension B.space ∧ Function.Injective a ∧ Function.Injective c ∧
    D = modulus (columns B.matrix c) a ∧
    columnSpace (columns B.matrix c) = columnSpace B.matrix ∧
    LinearIndependent ℝ (B.selected c) ∧ Submodule.span ℝ (Set.range (B.selected c)) = B.space ∧
    ∀ i, SimpleCycle (T.visit (c i).1).graph (B.cycle (c i).1 (c i).2) ∧ B.selected c i ∈ C

def CatalogueRescan : Prop :=
  ∃ b, ∀ {d L P X Y U : ℕ} (C : Finset (Stock d)) (S : ℕ → Finset (Space d))
    (F Z : Journey d) (A : Middle d) (J V W : Finset (Fin d)),
    SpanCatalogue d P C S → LocalBound F P → Z.graph ⊆ F.graph →
    d ≤ L → P ≤ L → Used Z L → Supported J (cycleSpace Z.graph) →
    A.Cut Z V W X Y U → A.middle ≠ [] → cycleSpace A.core.graph = cycleSpace Z.graph →
    ∃ l, ∃ T : Track d l, l ≤ L+1 ∧
      T.Realizes Z.graph A.first A.middle A.last (cycleSpace Z.graph) P ∧
      ∃ r D, ∃ B : Spine d l r, ∃ c,
        Centre Z A (cycleSpace Z.graph) J T (elementary b L) P D B c ∧ CatalogueBasis C T B D

end VASS.Ordinary.Raw.Terminal
