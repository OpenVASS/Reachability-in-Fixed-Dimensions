import Statements.ReturnPrices
import Statements.Aligned

/-! WA D.3. Split a guarded return into small nonempty circulations.
Each circulation restores the guarded counters and passes every weak test.
The actual walk need only realize their combined inventory. -/

namespace VASS.Ordinary.Travel.Pricing

def groupSize (d L V r : ℕ) :=
  let b := blockSize d L V
  Linear.chunkSize r (b * V + 1) * b

structure WeakBlock {d : ℕ} {J : Type} (G : List (Arc d)) (S : Finset (Fin d))
    (A : J → Arc d → ℤ) (B : ℕ) (w : List (Arc d)) : Prop extends Block G S B w where
  nonempty : w ≠ []
  tests : ∀ j, 0 ≤ reading (A j) w

def WeakBlocks : Prop :=
  ∀ {d : ℕ} {J : Type} [Fintype J] (G w : List (Arc d)) (p : ℕ) (S : Finset (Fin d))
    (A : J → Arc d → ℤ) (L V : ℕ), G.length ≤ L → BoundUpdates G V → Limited G A V →
    Walk G p w p → Restores S w → (∀ j, 0 ≤ reading (A j) w) →
    ∃ ts : List (List (Arc d)), w.Perm ts.flatten ∧
      ∀ b ∈ ts, WeakBlock G S A (groupSize d L V (Fintype.card J)) b

end VASS.Ordinary.Travel.Pricing
