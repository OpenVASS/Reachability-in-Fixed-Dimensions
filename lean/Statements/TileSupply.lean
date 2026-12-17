import Statements.TilePacking

/-! CI §2. Discard rare patterns after collecting all blocks at
one position. Only the graph, base range and block length enter
the number of possible inventory types. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

variable {d : ℕ}

def types (d L m b : ℕ) := bases d L m * (b+1)^L

def loss (d L m b n P R : ℕ) := n*bases d L m + types d L m b * (P*R) * b

structure Supply (G : List (Arc d)) (S : Finset (Fin d)) (p : ℕ) (x : Row d)
    (w : List (Arc d)) (q m b P R : ℕ) (s : Multiset (Pattern d)) : Prop where
  valid : ∀ e ∈ s, e.Valid G S m b
  many : ∀ e ∈ s, P*R ≤ s.count e
  part : s.bind Pattern.letters ≤ (w : Multiset (Arc d))
  use : ∀ as : List (Action d), as.length ≤ P →
    (∀ a ∈ as, a.Valid G S ∧ a.pattern ∈ s ∧ a.copiesUsed ≤ R) →
    ∃ y, Walk G p y q ∧ Legal S x y ∧
      (∀ i ∈ S, effect y i = effect w i) ∧ (y ++ as.flatMap Action.erased).Perm w

def TileSupply : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (S : Finset (Fin d)) (p : ℕ) (x : Row d)
    (w : List (Arc d)) (q m b n P R L : ℕ), G.length ≤ L →
    Walk G p w q → Legal S x w → w.length ≤ n*b →
    ∃ s, Supply G S p x w q m b P R s ∧ s.toFinset.card ≤ types d L m b ∧
      w.length ≤ covered s + missed (small S m) x w + loss d L m b n P R

end VASS.Ordinary.Travel.Pricing.Tiles
