import Statements.PrivateSites

/-! Replacement of any list of simultaneous movements on a failed
prefix. The chosen sites sum consecutive groups without reordering,
so every retained stock occurs on the original list. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

inductive OfferedList (G : List (Arc d)) (A : Chunk d) :
    ℕ → ℕ → List (Stock d) → Prop
  | nil {l r} : l ≤ r → OfferedList G A l r []
  | cons {l r k v m} : l ≤ k → k ≤ r → OfferedAt G A k v →
      OfferedList G A k r m → OfferedList G A l r (v::m)

inductive Coarsens : List (Stock d) → List (Stock d) → Prop
  | nil : Coarsens [] []
  | cons {u v t : List (Stock d)} : Coarsens v t → Coarsens (u++v) (u.sum::t)

def FailedSelection : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (L s B r T n : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) → 2 ≤ r →
    n ≤ A.word.length →
    rankOn H A.waiting ≤ r + rankOn H
      (Unraised G A.waiting A.start.pc (marking A.start) B (A.word.take n)) →
    let M := selectionCost c r 1 (L+s+B)
    ∀ a b, a ≤ b → b ≤ n → ∀ m, OfferedList G A a b m →
      ∃ t, AtPeaks G A M T a b t ∧ t.length ≤ M ∧ Coarsens m (t.map Site.move) ∧
        billSum t = m.sum ∧ (∀ l, l <+: t → ∃ u, u <+: m ∧ billSum l = u.sum) ∧
        (t.map (fun Y => Selection.variation Y.move)).sum ≤ (m.map Selection.variation).sum

end VASS.Ordinary.Raw.Terminal
