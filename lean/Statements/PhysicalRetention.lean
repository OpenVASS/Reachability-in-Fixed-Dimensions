import Statements.VisitRetention

/-! Single-visit retention with a bound on the total variation of
all physical coordinates. The request only charges the tested ones. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L H M : ℕ} {G : List (Arc d)} {A : Chunk d}
  {T R J : Finset (Fin d)} {x y z : Stock d} {p q r : List (Stock d)}
  {I : Letter d P} {C : Visit d P} {cs ds : List (Visit d P)}
  {S : Positions d n P} {N : Type} [Fintype N]
  {e : N → Timeline.Step n T (Fee d P)} {μ : N → ℝ} {f : Fin n → Stock d}

def PhysicalRetention (G : List (Arc d)) (A : Chunk d) (P : ℕ)
    (T : Finset (Fin d)) (K : ℕ) :=
  ∀ C : Visit d P, C.Valid G A → ∀ x y, Ledger.Paid T x C.moves →
    (∀ i ∈ T, 0 ≤ y i) → (∀ i ∈ T, y i ≤ (x+C.moves.sum) i) →
    ∃ q, OfferedList G A C.first C.last q ∧ Budget C.letter C.moves q ∧
      MeetsRequest T K x y q ∧ 16 * travel Finset.univ q ≤ K * mass T y

def UniformPhysical : Prop :=
  ∃ c, 1 ≤ c ∧ ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (P L : ℕ),
    d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L →
    PhysicalRetention G A P T (selectionCost c 3 1 L)

end VASS.Ordinary.Raw.Terminal.Retain
