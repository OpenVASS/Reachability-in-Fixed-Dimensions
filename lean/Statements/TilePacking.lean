import Statements.TileEdits

/-! WA E.4. Ignore the free coordinates and charge each uncovered
initial cut to either a failed smallness test or a distinct projected
configuration in its block. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open scoped Classical

variable {d : ℕ}

def small (S : Finset (Fin d)) (m : ℕ) (x : Row d) :=
  ∀ i ∈ S, x i ≤ m

noncomputable def missed (good : Row d → Prop) (x : Row d) : List (Arc d) → ℕ
  | [] => 0
  | a::w => (if good x then 0 else 1) + missed good (x + a.change) w

def Pattern.Valid (G : List (Arc d)) (S : Finset (Fin d)) (m b : ℕ) (e : Pattern d) :=
  (∀ i, e.base.stock i ≤ m) ∧ e.letters.card ≤ b ∧
    ∃ w : List (Arc d), w ≠ [] ∧ (w : Multiset (Arc d)) = e.letters ∧
      Return G S S (Raw.Terminal.marking e.base) e.base.pc w

def covered (s : Multiset (Pattern d)) := (s.bind Pattern.letters).card

def bases (d L m : ℕ) := L * (m+1)^d

def TilePacking : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (S : Finset (Fin d)) (p : ℕ) (x : Row d)
    (w : List (Arc d)) (q m b n : ℕ), Walk G p w q → Legal S x w → w.length ≤ n*b →
    ∃ s, Packed G S p x w q s ∧ (∀ e ∈ s, e.Valid G S m b) ∧
      w.length ≤ covered s + missed (small S m) x w + n * bases d G.length m

end VASS.Ordinary.Travel.Pricing.Tiles
