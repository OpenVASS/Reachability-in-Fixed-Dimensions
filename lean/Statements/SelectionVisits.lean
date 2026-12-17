import Statements.SelectionPart

/-! A failed cumulative test bounds some rows of the waiting
set on the entire prefix. Exact storage may make many new visits,
but the projected rank lost on that prefix is paid just once. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ} {P : Portion d} {ps : List (Portion d)}

def StorageRank : Prop :=
  ∀ {d : ℕ} (G K : List (Arc d)) (f : ℕ → ℕ) (H : Space d) (W F : Finset (Fin d)),
    cycleSpace G ≤ H → F ⊆ W → (∀ a ∈ K, relabel f a ∈ G) →
    (∀ p w, Walk K p w p → Restores F w) →
    rankOn (cycleSpace K) W + rankOn H F ≤ rankOn H W

def SelectionVisits : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (W F : Finset (Fin d))
    (x y : Config d) (w : List (Arc d)) (L s B r : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H → F ⊆ W →
    Run G x w y → (∀ i ∈ W, x.stock i ≤ s) → Travel.Below F (marking x) w B →
    2 ≤ r → rankOn H W ≤ r + rankOn H F →
    WithinCuts G W x.pc y.pc (marking x) w (selectionCost c r 1 (L+s+B))

def SelectionRemainder : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (L s h U r : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H → A.Good G s h U →
    2 ≤ r → rankOn H A.waiting ≤ r + rankOn H A.after →
    ∃ t, Selected G Finset.univ A (selectionCost c r 1 (L+s))
      (selectionCost c r 1 (L+s+U)) t

end VASS.Ordinary.Raw.Terminal
