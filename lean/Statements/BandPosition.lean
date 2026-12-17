import Statements.TileSupply

/-! WA E.4. One full position in a band, with both endpoint estimates
for every site left out of the free set. The parameter scale is the
integer reciprocal of the fractional allowance. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

structure Band where
  edge : ℕ
  low : ℕ
  block : ℕ
  blocks : ℕ
  requests : ℕ
  copies : ℕ
  scale : ℕ

def Band.length (E : Band) := E.blocks * E.block

def Band.budget (E : Band) := E.length * E.edge

def Band.top (E : Band) := 10 * E.budget

structure Band.Sized (E : Band) (d : ℕ) : Prop where
  edge : 1 ≤ E.edge
  scale : 1 ≤ E.scale
  large : E.scale * (E.low + E.edge + 1) ≤ E.length
  fits : E.requests * E.copies * E.block ≤ E.length
  discards : E.scale * loss d E.edge E.low E.block E.blocks E.requests E.copies ≤ 2 * E.length

variable {d : ℕ}

def Band.clear (E : Band) (S : Finset (Fin d)) (x : Row d) :=
  ∀ i ∈ S, x i ≤ E.low ∨ (E.top:ℤ) ≤ x i

structure Place (d : ℕ) where
  free : Finset (Fin d)
  pool : Multiset (Pattern d)

def Place.unused (X : Place d) (w : List (Arc d)) := w.length - covered X.pool

def Band.margin (E : Band) (m : ℕ) := E.low + 6 * E.edge * (m+1)

structure Place.Valid (E : Band) (G : List (Arc d)) (S : Finset (Fin d)) (k p : ℕ)
    (x : Row d) (w : List (Arc d)) (q : ℕ) (X : Place d) : Prop where
  free : X.free ⊆ S
  rank : (S \ X.free).card ≤ k
  high : ∀ i ∈ X.free, (5 * E.budget : ℕ) ≤ x i
  supply : Supply G (S \ X.free) p x w q E.low E.block E.requests E.copies X.pool
  lost : E.scale * X.unused w ≤ E.scale * missed (E.clear S) x w + 2 * E.length
  endpoints : ∀ i ∈ S \ X.free,
    x i ≤ E.margin (missed (E.clear S) x w) ∧
    x i + effect w i ≤ E.margin (missed (E.clear S) x w)

def BandPosition : Prop :=
  ∀ {d : ℕ} (E : Band) (G : List (Arc d)) (S : Finset (Fin d)) (k p : ℕ)
    (x : Row d) (w : List (Arc d)) (q : ℕ), E.Sized d → G.length ≤ E.edge →
    BoundUpdates G E.edge → S.card ≤ k+1 → (∃ i ∈ S, (E.top:ℤ) < x i) →
    Walk G p w q → Legal S x w → w.length = E.length →
    ∃ X : Place d, X.Valid E G S k p x w q

end VASS.Ordinary.Travel.Pricing.Tiles
