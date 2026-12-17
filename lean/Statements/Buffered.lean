import Statements.Inventory
import Statements.DeepSplit

/-! Appendix A.1 of the three-quarter argument. The prefix and the
reversed suffix are paid at the original stock. Multiplication of
the inventory supplies the intervening Euler circuits with credit. -/

namespace VASS.Ordinary

def BufferedCircuit : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p : ℕ) (V : ℕ)
    (S : Finset (Fin d)) (x : Row d) (P Q t g : List (Arc d)) (m N n : ℕ),
    Rooted G p → BoundUpdates G V →
    Walk G p P p → Walk G p Q p → Legal S x P → Legal S x (back Q) →
    (∀ i ∈ S, 1 ≤ effect P i ∧ effect Q i ≤ -1) →
    Balanced t → Balanced g → t ⊆ G → G ⊆ t → g ⊆ G →
    Restores S t → Restores S g → P.length + Q.length + 1 ≤ m →
    V * (m * t.length + N * g.length) ≤ n →
    ∃ w, Walk G p w p ∧ Legal S x w ∧ Restores S w ∧
      w.Perm (copies (copies t m ++ copies g N) n)

end VASS.Ordinary
