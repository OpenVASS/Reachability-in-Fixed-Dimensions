import Statements.Inventory

/-! Small restoring inventories for TQ A.2 and A.3. Bounds use the
individual graph data and the number of homogeneous constraints.
No bound on the number of simple cycles or the old length is used. -/

namespace VASS.Linear

def chunkSize (d M : ℕ) :=
  let k := (2*M+1)^d
  k * box k d M

def ZeroSumPartition : Prop :=
  ∀ {α : Type} {d : ℕ} (f : α → Fin d → ℤ) (l : List α) (M : ℕ),
    (∀ a ∈ l, ∀ i, (f a i).natAbs ≤ M) → (∀ i, (l.map fun a => f a i).sum = 0) →
    ∃ ps : List (List α), l.Perm ps.flatten ∧
      ∀ b ∈ ps, b.length ≤ chunkSize d M ∧ ∀ i, (b.map fun a => f a i).sum = 0

end VASS.Linear

namespace VASS.Ordinary

variable {d : ℕ}

def blockSize (d L V : ℕ) := Linear.chunkSize d (L*V) * L

structure Block (G : List (Arc d)) (S : Finset (Fin d)) (L : ℕ) (b : List (Arc d)) : Prop where
  sub : b ⊆ G
  balanced : Balanced b
  length : b.length ≤ L
  zero : Restores S b

def SmallCirculations : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p : ℕ) (w : List (Arc d))
    (S : Finset (Fin d)) (L V : ℕ),
    G.length ≤ L → BoundUpdates G V → Walk G p w p → Restores S w →
    let B := blockSize d L V
    (∃ bs : List (List (Arc d)), w.Perm bs.flatten ∧ ∀ b ∈ bs, Block G S B b) ∧
    (∃ t, Block G S (L*B) t ∧ t ⊆ w ∧ w ⊆ t)

end VASS.Ordinary
