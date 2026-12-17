import Statements.VisitRetention

/-! WA B.1 for projected returns. The tests on inventory are weak
homogeneous integral inequalities. A replacement pays its own length.
Stocks and prices include the expenditure coordinates. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear.Timeline Matrix

variable {d L M H R C E k r h : ℕ} {I J K : Type}

def reading (a : Arc d → ℤ) (w : List (Arc d)) := (w.map a).sum

def readings (A : I → Arc d → ℤ) (w : List (Arc d)) (i : I) : ℝ := reading (A i) w

def Limited (G : List (Arc d)) (A : I → Arc d → ℤ) (L : ℕ) :=
  ∀ i a, a ∈ G → (A i a).natAbs ≤ L

structure Query (d : ℕ) (J : Type) where
  graph : List (Arc d)
  guard : Finset (Fin d)
  base : Config d
  word : List (Arc d)
  test : J → Arc d → ℤ

def Query.accepts (Q : Query d J) (w : List (Arc d)) :=
  Return Q.graph Q.guard Q.guard (Raw.Terminal.marking Q.base) Q.base.pc w ∧
    ∀ j, 0 ≤ reading (Q.test j) w

structure Query.Ready (Q : Query d J) (L : ℕ) : Prop where
  edges : Q.graph.length ≤ L
  updates : BoundUpdates Q.graph L
  tests : Limited Q.graph Q.test L
  allowed : Q.accepts Q.word

/-- The erased list is the nonnegative difference of inventories. -/
def Query.substitute (Q : Query d J) (r : ℕ) (y : List (Arc d)) :=
  Q.accepts y ∧ ∃ u, (y ++ u).Perm (copies Q.word r)

def HighBound (L C : ℕ) :=
  ∀ {d : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K],
    d ≤ L → Fintype.card I ≤ L → Fintype.card J ≤ L →
    ∀ (Q : K → Query d J) (E : ℕ), (∀ a, (Q a).Ready L) → 1 ≤ E →
      ∃ R : ℕ, 1 ≤ R ∧
        ∀ (A : K → I → Arc d → ℤ) (h : ℕ) (F : Account I) (date : K → ℕ) (x : K → ℝ),
          let v := fun a => readings (A a) (Q a).word
          (∀ a, Limited (Q a).graph (A a) L) → 0 < h → F.Pays h date v x →
          (∀ t i, 1 ≤ F.rate t i) →
          (∀ a, x a ≠ 0 → ∀ r, 1 ≤ r → r ≤ R → ∀ y, (Q a).substitute r y →
            -((L:ℝ) * y.length) ≤ F.rate (date a) ⬝ᵥ readings (A a) y) →
          -F.value date v x ≤ C * (size (F.input 0) + F.charge h +
            (∑ a, x a * (Q a).word.length) / (E:ℝ))

def HighPrices : Prop :=
  ∃ c, 1 ≤ c ∧ ∀ L, 1 ≤ L → HighBound L (Raw.Terminal.selectionCost c 3 1 L)

end VASS.Ordinary.Travel.Pricing

namespace VASS.Ordinary.Raw.Terminal.Retain

def ReturnPrices : Prop := Travel.Pricing.HighPrices → UniformPrices

end VASS.Ordinary.Raw.Terminal.Retain
