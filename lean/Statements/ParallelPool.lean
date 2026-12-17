import Statements.FaceSections

/-! TM §§3–4 and PA §1. The retained component supplies a
prefix, the first pool receives a correction from the remaining
assignment and a later pool pays the large residual. All changes
at one visit are made simultaneously. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P : ℕ}

def ParallelTail (V : Space d) (T : Finset (Fin d)) (Z : Reservation d)
    (x : Stock d) (cs fs : List (Visit d P)) (F : Visit d P)
    (ds : List (Visit d P)) (β : ℝ) :=
  ∀ (σ δ : ℝ) (y : Stock d), 1/2 ≤ σ → 0 ≤ δ → δ ≤ σ → F.letter.admits y →
    ∃ u, Assigned Visit.letter Letter.generates (F::ds) u ∧
      Z.Settles V T
        (scaled β (moves (cs++F::ds)) ++ scaled (σ-δ) F.moves ++ [y] ++ scaled σ (moves ds))
        (scaled β (moves fs)++u) ∧
      ∀ z : Stock d, (∀ i ∈ T, 0 ≤ z i) →
        (∀ i ∈ T, β*(x+(moves fs).sum) i + σ*(x+(moves cs).sum) i +
          δ*F.moves.sum i - y i ≤ z i) → Ledger.Paid T z u

def ParallelPool : Prop :=
  ∀ {d P a b j k l : ℕ} (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (T R D : Finset (Fin d)) (Z : Reservation d) (x : Stock d)
    (cs us es vs fs : List (Visit d P)) (F E : Visit d P)
    (m t r : List (Stock d)) (β : ℝ) (h : Stock d),
    Visits G A b j (F::us) → Visits G A j k (E::es) → Visits G A k l vs →
    Ledger.Paid T x (moves (cs++(F::us)++(E::es)++vs)) →
    PaidBlock G A T R D a b x cs (F::us) (E::es) vs fs m t r →
    0 ≤ β → E.letter.admits h →
    Z.Settles V T (scaled (1/2) E.moves ++ scaled β r) [h] →
    ParallelTail V T Z x cs fs F (us++(E::es)++vs) β

end VASS.Ordinary.Raw.Terminal.Redemption
