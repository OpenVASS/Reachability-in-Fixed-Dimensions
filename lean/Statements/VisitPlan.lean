import Statements.OrthantReturns
import Statements.RetentionCost

/-! WA §6.1 and B.2, in the projected graph. Each old movement
has its own position, even across ties. New words at that position
have the same weak signs on all physical sites. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

structure Positions (d n P : ℕ) where
  graph : List (Arc d)
  guard : Finset (Fin d)
  letter : Letter d P
  base : Fin n → Config d
  old : Fin n → Stock d

def Positions.offers (S : Positions d n P) (t : Fin n) :=
  Travel.Offers S.graph S.guard (S.base t).pc (marking (S.base t))

def Positions.accepts (S : Positions d n P) (t : Fin n) (w : List (Arc d)) :=
  Return S.graph S.guard S.guard (marking (S.base t)) (S.base t).pc w ∧
    SameSigns (S.old t) (liftRow (effect w))

structure Positions.Valid (S : Positions d n P) : Prop where
  source : ∀ t, S.offers t (S.old t)
  includes : ∀ t z, S.offers t z → S.letter.admits z

noncomputable def Positions.step (S : Positions d n P) (T : Finset (Fin d))
    (t : Fin n) (w : List (Arc d)) : Timeline.Step n T (Fee d P) where
  time := t
  change i := liftRow (effect w) i
  pay := spent S.letter [liftRow (effect w)]
  cost := w.length

noncomputable def Positions.job (S : Positions d n P) (T : Finset (Fin d))
    (x y : Stock d) : Job n T (Fee d P) where
  start i := x i
  request i := y i
  budget := spent S.letter (List.ofFn S.old)
  legal z := ∃ w, S.accepts z.time w ∧ S.step T z.time w = z

def rateBound (d P L : ℕ) :=
  8 * (1 + (d + Fintype.card (Fee d P) * (d * rowBound d P + 2)) * L)

def VisitPlan : Prop :=
  ∀ {d n P : ℕ} (S : Positions d n P) (T : Finset (Fin d)) (x y : Stock d) (L : ℕ),
    S.Valid → BoundUpdates S.graph L → Paid T x (List.ofFn S.old) →
    (∀ i ∈ T, 0 ≤ y i) → (∀ i ∈ T, y i ≤ (x+(List.ofFn S.old).sum) i) →
    let A := S.job T x y
    A.Consistent ∧ (∀ z, A.legal z → z.Bounded (rateBound d P L)) ∧ Solvable A ∧
      ∀ {N : Type} [Fintype N] (e : N → Timeline.Step n T (Fee d P)) (μ : N → ℝ),
        Plan A e μ → ∃ f : Fin n → Stock d,
          (∀ t, S.offers t (f t) ∧ SameSigns (S.old t) (f t)) ∧
          Budget S.letter (List.ofFn S.old) (List.ofFn f) ∧
          Paid T x (List.ofFn f) ∧ (∀ i ∈ T, y i ≤ (x+(List.ofFn f).sum) i) ∧
          travel T (List.ofFn f) = motion e μ n ∧
          ∀ h, mass T (x+((List.ofFn f).take h).sum) = size (A.stock e μ h)

end Retain
end VASS.Ordinary.Raw.Terminal
