import Statements.VisitReadings

/-! Two local requests suffice. One handles words without an opening
on a low face. The other handles a fixed face with repeated support,
after a successful test at the first visit of the supply section. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

variable {d P : ℕ}

def NoFace (K : Space d) (T : Finset (Fin d)) (β : ℝ) (x : Stock d)
    (cs : List (Visit d P)) :=
  ∀ us V vs, cs = us++V::vs → ∀ S, ¬ LowFace K T S (x+(moves us).sum) β

structure ReadingRules (G : List (Arc d)) (C : Chunk d) (K : Space d)
    (T : Finset (Fin d)) (β : ℝ) (s : ℕ → ℝ)
    (Y : Stock d → List (Visit d P) → Prop) (μ R : ℕ → ℕ) (p q k e : ℕ) : Prop where
  split : ∀ x u v, Y x (u++v) → Y x u ∧ Y (x+(moves u).sum) v
  plain : ∀ a b x cs, Visits G C a b cs → Y x cs → Ledger.Paid T x (moves cs) →
    NoFace K T β x cs → Ask G C T x a b cs μ R p q e
  supported : ∀ j, p ≤ j → j ≤ q →
    ∀ a b x S us (V : Visit d P) ds es vs,
      let cs := us++(V::ds)++es++vs
      Visits G C a b cs → Y x cs → Ledger.Paid T x (moves cs) →
      AllRaised G C (R j) V.last → SupportWord K T S β s (k+1) x us (V::ds) es vs →
      Ask G C T x a b cs μ R p j e

noncomputable def readingCount (d P k e : ℕ) :=
  count (k+2) (Fintype.card (Profile d (Letter d P)))
    (Fintype.card (Finset (Fin d))) * (e+1)

def ReadingRequest : Prop :=
  ∀ {d P : ℕ} (G : List (Arc d)) (C : Chunk d) (K : Space d)
    (T : Finset (Fin d)) (β : ℝ) (s : ℕ → ℝ)
    (Y : Stock d → List (Visit d P) → Prop) (μ R : ℕ → ℕ) (p q k e : ℕ),
    VisitTest G C P μ → Monotone R → Monotone s →
    ReadingRules G C K T β s Y μ R p q k e →
    ∀ a b x cs, Visits G C a b cs → Y x cs → Ledger.Paid T x (moves cs) →
      Ask G C T x a b cs μ R p q (readingCount d P k e)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
