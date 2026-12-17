import Statements.SelectionWord
import Statements.ThinStore

/-! A sequence of cumulative peak tests at component exits.
An unused interval of prescribed width survives at the chosen
height. The price is linear in the number of visits. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G K w u v : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Z : Finset (Fin d)} {t : List (Site d)} {i : Fin d}
    {js : List (Journey d)} {bs : List (Arc d)} {R : ℕ → ℕ} {n : ℕ} {e : Arc d}


def VisitCrossing : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (L s h U r : ℕ)
    (js : List (Journey d)) (bs : List (Arc d)) (R : ℕ → ℕ) (p q n : ℕ),
    BoundUpdates G L → A.Good G s h U → Responsive A.waiting H →
    rankOn H A.waiting ≤ r+1 → A.after = ∅ →
    ComponentRoute G A.start A.word A.finish js bs →
    s ≤ R p → R q ≤ h → p + js.length * n ≤ q →
    ∃ a b, p ≤ a ∧ b ≤ q ∧ a+n ≤ b ∧ Crosses G H A r (R a + L) (R b)

def SelectionCrossing : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (L s h U r : ℕ)
    (js : List (Journey d)) (bs : List (Arc d)) (R : ℕ → ℕ) (p q n : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H → A.Good G s h U →
    Responsive A.waiting H → rankOn H A.waiting ≤ r+1 → 2 ≤ r →
    ComponentRoute G A.start A.word A.finish js bs →
    Monotone R → s ≤ R p → R q ≤ h → p + js.length * n ≤ q →
    ∃ a b, p ≤ a ∧ b ≤ q ∧ a+n ≤ b ∧
      let M := selectionCost c r 1 (L+R a)
      let E := selectionCost c r 1 (L+U+s)
      ∃ t, Licensed G A M (R b) t ∧ t.length ≤ M ∧
        (∀ i, ∀ u v, t = u ++ v → -(E : ℝ) ≤ (A.start.stock i : ℝ) + billSum u i) ∧
        ∀ i, |(A.start.stock i : ℝ) + billSum t i - A.finish.stock i| ≤ E

end VASS.Ordinary.Raw.Terminal
