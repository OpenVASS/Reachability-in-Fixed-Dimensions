import Statements.VisitPlan

/-! WA Lemma 9 from the positive price estimate (B.3). Positions
come from the visit itself. Membership of a letter's cone is not
an extra assumption about the new movements. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

def PricesAt (G : List (Arc d)) (W T : Finset (Fin d)) (P L H : ℕ) :=
  ∀ {n : ℕ} (S : Positions d n P) (x y : Stock d), S.graph = G → S.guard = W → S.Valid →
    (S.job T x y).Positive (rateBound d P L) H

def VisitRetention : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (P L H K : ℕ),
    BoundUpdates G L → 1 ≤ H → 10*H ≤ K → PricesAt G A.waiting T P L H →
    Retention G A P T K

/-- Uniform (B.3) at the single precision needed in WA B. -/
def UniformPrices : Prop :=
  ∃ c, 1 ≤ c ∧ ∀ {d : ℕ} (G : List (Arc d)) (W T : Finset (Fin d)) (P L : ℕ),
    d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L →
    PricesAt G W T P L (selectionCost c 3 1 L)

/-- One constant for all stock tests, bases, visits and requests.
There is no charge for the number of positions or the word length. -/
def UniformRetention : Prop :=
  ∃ c, 1 ≤ c ∧ ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (P L : ℕ),
    d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L →
    Retention G A P T (selectionCost c 3 1 L)

def UniformTransfer : Prop := UniformPrices → UniformRetention

end Retain
end VASS.Ordinary.Raw.Terminal
