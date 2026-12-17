import Statements.SharedPeaks
import Statements.SelectionVisits

/-! A failed prefix test also covers all private returns based
anywhere in that prefix. The return need not be part of the given
comparison. Two thresholds play different roles here. B is used
to store enough independent rows. T is the eventual request. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

noncomputable def Unraised (G : List (Arc d)) (W : Finset (Fin d))
    (p : ℕ) (α : Row d) (T : ℕ) (w : List (Arc d)) := by
  classical
  exact W.filter fun i => ¬Raised G W p α T w i

def WithReturns (G : List (Arc d)) (W : Finset (Fin d)) (p : ℕ)
    (α : Row d) (w : List (Arc d)) (F : Finset (Fin d)) (B : ℕ) :=
  Travel.Below F α w B ∧
  ∀ u v q, w = u++v → Walk G p u q →
    ∀ g, Return G W W (α + effect u) q g → Travel.Below F (α + effect u) g B

def PrivatePeaks : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (W : Finset (Fin d)) (p q : ℕ)
    (α : Row d) (w : List (Arc d)) (L s B r T : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Walk G p w q → Legal W α w → (∀ i ∈ W, α i ≤ s) → 2 ≤ r →
    rankOn H W ≤ r + rankOn H (Unraised G W p α B w) →
    WithReturns G W p α w (Unraised G W p α T w) (selectionCost c r 1 (L+s+B))

end VASS.Ordinary.Raw.Terminal
