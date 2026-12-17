import Statements.Paths

/-! Ordered words and their arc inventories. A permutation preserves
all edge multiplicities. A balanced inventory by itself need not be
connected. Legal checks only the selected sites. -/

namespace VASS.Ordinary

variable {d : ℕ}

def copies (w : List (Arc d)) (n : ℕ) := (List.replicate n w).flatten

def Balanced (w : List (Arc d)) :=
  (w.map Arc.src).Perm (w.map Arc.dst)

def Rooted (G : List (Arc d)) (p : ℕ) :=
  ∀ a ∈ G, ReachControl G p a.src

def BoundUpdates (G : List (Arc d)) (V : ℕ) :=
  ∀ a ∈ G, ∀ i, (a.change i).natAbs ≤ V

def Legal (S : Finset (Fin d)) (x : Row d) (w : List (Arc d)) :=
  ∀ u v, w = u ++ v → ∀ i ∈ S, 0 ≤ x i + effect u i

def Restores (S : Finset (Fin d)) (w : List (Arc d)) :=
  ∀ i ∈ S, effect w i = 0

def EulerCircuit : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p : ℕ) (w : List (Arc d)),
    Rooted G p → w ⊆ G → G ⊆ w → Balanced w →
    ∃ v, Walk G p v p ∧ v.Perm w

end VASS.Ordinary
