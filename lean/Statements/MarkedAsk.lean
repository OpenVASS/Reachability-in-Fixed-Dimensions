import Statements.MarkSchedule
import Statements.PaidVisits

/-! RR Section 4 on actual visit words. The predicate Y records the
data unchanged when either end of the word is shortened. The success
hypothesis only has to cover long sequences with repeated labels. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Ledger Retain Greedy Greedy.Marks

variable {d P : ℕ} {X A I : Type}

def Interval (G : List (Arc d)) (C : Chunk d) (T : Finset (Fin d)) (f : X → Visit d P)
    (Y : Stock d → List X → Prop) (μ R : ℕ → ℕ) (p q n : ℕ) (w : List X) :=
  ∀ (a b : ℕ) (x : Stock d), Visits G C a b (w.map f) → Y x w →
    Ledger.Paid T x (moves (w.map f)) → Ask G C T x a b (w.map f) μ R p q n

structure MarkRules (G : List (Arc d)) (C : Chunk d) (T : Finset (Fin d)) (f : X → Visit d P)
    (Y : Stock d → List X → Prop) (mark : X → Finset A) (label : A → List X → I)
    (μ R : ℕ → ℕ) (p q k e : ℕ) : Prop where
  split : ∀ x u v, Y x (u++v) → Y x u ∧ Y (x+(moves (u.map f)).sum) v
  plain : ∀ w, Only mark ∅ w → Interval G C T f Y μ R p q e w
  success : ∀ (z : A) (gs : List (List X)) (V : X) (t : List X) (hs : List (List X)) (S : Finset I),
    Marked mark z (gs++(V::t)::hs) → Uses (label z) S (gs++(V::t)::hs) →
    Greedy.Blocks (label z) S (k+1) ((V::t)::hs) →
    ∀ j, p ≤ j → j ≤ q → AllRaised G C (R j) (f V).last →
      Interval G C T f Y μ R p j e (gs.flatten ++ V::(t++hs.flatten))

def MarkedAsk : Prop :=
  ∀ {d P : ℕ} {X A I : Type} [Fintype A] [Fintype I]
    (G : List (Arc d)) (C : Chunk d) (T : Finset (Fin d)) (f : X → Visit d P)
    (Y : Stock d → List X → Prop) (mark : X → Finset A) (label : A → List X → I)
    (μ R : ℕ → ℕ) (p q k e : ℕ),
    VisitTest G C P μ → Monotone R → MarkRules G C T f Y mark label μ R p q k e →
    ∀ w : List X, Interval G C T f Y μ R p q
      (count k (Fintype.card I) (Fintype.card A) * (e+1)) w

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
