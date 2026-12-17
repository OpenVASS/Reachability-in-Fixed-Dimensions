import Statements.Conic
import Statements.Approximate
import Statements.FixedDirection

/-! A simultaneous position in the joint rank-three calculation.
The n chosen integral columns are independent of the eventual
multiplicities. The short returns carry a common multiplier. The
excess inventory pays for access and is bounded separately. -/

namespace VASS.Ordinary.Travel

open Linear Linear.Ordered

variable {d n : ℕ}

def OptionAt (G : List (Arc d)) (S : Finset (Fin d)) (p : ℕ) (x : Row d) (v : Stock d) :=
  ∃ w, Return G S S x p w ∧ liftRow (effect w) = v

def Offers (G : List (Arc d)) (S : Finset (Fin d)) (p : ℕ) (x : Row d) :=
  Conic (OptionAt G S p x)

def clipped (x : Row d) (B : ℕ) : Row d := fun i => min (x i) (B : ℤ)

structure Pool (d n : ℕ) where
  column : Fin n → Row d
  trace : Fin n → List (Arc d)

def Pool.Plans (P : Pool d n) (v : Stock d) :=
  ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • liftRow (P.column i) = v

structure Pool.Valid (P : Pool d n) (G : List (Arc d)) (S : Finset (Fin d))
    (p : ℕ) (x : Row d) (B V K U E : ℕ) : Prop where
  size : ∀ z i, (P.column z i).natAbs ≤ B
  restores : ∀ z, ∀ i ∈ S, P.column z i = 0
  block : ∀ z, ∃ b, Block G S U b ∧ effect b = P.column z
  returns : ∀ z, Return G S S (clipped x (V*U)) p (P.trace z)
  length : ∀ z, (P.trace z).length ≤ U
  error : ∀ z i, E * (effect (P.trace z) i - K*P.column z i).natAbs ≤ K*V

def PoolRule : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (S : Finset (Fin d)) (p : ℕ)
    (x : Row d) (v : Stock d) (L V M E : ℕ), G.length ≤ L → BoundUpdates G V →
    (∀ i ∈ S, x i ≤ M ∨ (cutoff d L V M E : ℤ) ≤ x i) →
    Offers G S p x v →
    let K := multiplier d L V M E
    let U := pieceSize d L V M + returnSize d L V M E
    0 < K ∧ ∃ n ≤ d, ∃ P : Pool d n, P.Plans v ∧
      P.Valid G S p x (pieceSize d L V M * V) V K U E

end VASS.Ordinary.Travel
