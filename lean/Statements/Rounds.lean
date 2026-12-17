import Statements.Supply

/-! Fixed-direction access, Section 2. Cost includes updates on sites
whose guards are ignored. Permutations certify the exact number of
copies in the travel inventory after removing the connections. -/

namespace VASS.Ordinary.Travel

variable {d : ℕ}

def toll (a : Arc d) := 1 + Finset.univ.sup (fun i => (a.change i).natAbs)

def effort (w : List (Arc d)) := (w.map toll).sum

def Protected (S : Finset (Fin d)) (A : ℕ) (w : List (Arc d)) :=
  Legal S (fun _ => A) w

structure CopiesAt (G : List (Arc d)) (p : ℕ) (g w : List (Arc d)) (k A : ℕ) : Prop where
  walk : Walk G p w p
  inventory : ∃ u, effort u ≤ A ∧ w.Perm (copies g k ++ u)

def connections (L V m : ℕ) := m * (2 * (L * (1+V)))

def roundCost (L V m M n : ℕ) := n * (M * connections L V m)

def Prescribed : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p L V M n k : ℕ) (C U : Finset (Fin d))
    (cs : List (List (Arc d))), G.length ≤ L → BoundUpdates G V →
    Supply G p C U cs → 0 < M → effort cs.flatten ≤ M → k < 2^n →
    let A := roundCost L V cs.length M n
    ∃ w, CopiesAt G p cs.flatten w k A ∧ Protected (C ∪ U) (M+A) w ∧
      effort w ≤ k*M+A ∧ ∀ i, (effect w i - k * effect cs.flatten i).natAbs ≤ A

end VASS.Ordinary.Travel
