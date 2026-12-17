import Statements.Blocks
import Statements.Scheme

/-! Decomposition into bounded lists of effects in a common
orthant. The original items and their multiplicities are retained. -/

namespace VASS.Linear

variable {d : ℕ}

def Aligned (y v : Fin d → ℤ) :=
  ∀ i, (0 ≤ y i → 0 ≤ v i) ∧ (y i ≤ 0 → v i ≤ 0)

def sumRows {α : Type} (f : α → Fin d → ℤ) (w : List α) : Fin d → ℤ :=
  fun i => (w.map fun a => f a i).sum

def AlignedPartition : Prop :=
  ∀ {α : Type} {d : ℕ} (f : α → Fin d → ℤ) (w : List α) (M : ℕ),
    (∀ a ∈ w, ∀ i, (f a i).natAbs ≤ M) →
    ∃ ps : List (List α), w.Perm ps.flatten ∧
      ∀ b ∈ ps, b.length ≤ chunkSize d (M+1) ∧ Aligned (sumRows f w) (sumRows f b)

end VASS.Linear

namespace VASS.Ordinary.Raw.Plane

variable {d : ℕ}

/-- One small list of simple cycles. Every insertion point is
accessible on the fixed walk a. -/
def Batch (G a : List (Arc d)) (B : ℕ) (cs : List (List (Arc d))) :=
  cs.length ≤ B ∧ ∀ c ∈ cs, SimpleCycle G c ∧ c ⊆ a

def BatchSplit : Prop :=
  ∃ b, ∀ {d : ℕ} (G w : List (Arc d)) (p L : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → Walk G p w p →
    let B := elementary b L
    ∃ a cs, ∃ (bs : List (List (List (Arc d)))), Walk G p a p ∧ a.length ≤ B ∧ w ⊆ a ∧
      Batch G a B cs ∧ (∀ t ∈ bs, Batch G a B t ∧ Linear.Aligned (effect w) (effect t.flatten)) ∧
      ∀ i, effect w i = effect a i + effect cs.flatten i +
        (bs.map fun t => effect t.flatten i).sum

end VASS.Ordinary.Raw.Plane
