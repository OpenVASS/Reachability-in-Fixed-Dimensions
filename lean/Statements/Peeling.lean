import Statements.Profiles

/-! Decompose an ordered series of opposite transfers into one
packet per work level, pure losses, and a bounded remainder.
Fixed-word errors at every cut can be as large as T. -/

namespace VASS.Ordinary.Raw.Reward.Layers

def left (p x : ℕ) (h : ℤ) := (x : ℤ)+p*h

def right (q y : ℕ) (h : ℤ) := (y : ℤ)-q*h

def Allows (n T p q X Y : ℕ) (d : ℕ → ℤ) (m : ℕ → ℕ) :=
  ∀ k ≤ n, -(T : ℤ) ≤ left p X (score d m k) ∧ -(T : ℤ) ≤ right q Y (score d m k)

def Protects (n T p q X Y : ℕ) (d : ℕ → ℤ) (m : ℕ → ℕ)
    (x y : ℕ) (r : ℕ → ℕ) :=
  ∀ k ≤ n,
    min (T : ℤ) (left p X (score d m k)) ≤ left p x (score d r k) ∧
    min (T : ℤ) (right q Y (score d m k)) ≤ right q y (score d r k)

def Steps (n : ℕ) (d : ℕ → ℤ) := ∀ k < n, d k = -1 ∨ d k = 0 ∨ d k = 1

def residual (T p q : ℕ) := (p+q)*(T+T+T+T+2)+T+T+1

def Peeling : Prop :=
  ∀ (n L T p q X Y : ℕ) (d g : ℕ → ℤ) (m : ℕ → ℕ),
    0 < p → 0 < q → Steps n d → (∀ k < n, (g k).natAbs ≤ L) →
    (∀ k < n, d k = 0 → g k ≤ 0) → Allows n T p q X Y d m →
    ∃ (I : Type) (_inst : Fintype I) (A : I → Packet) (x y : ℕ) (r : ℕ → ℕ),
      (∀ i, Profile n d g L (A i)) ∧ Protects n T p q X Y d m x y r ∧
      x+y ≤ residual T p q ∧ (∀ k < n, r k ≤ residual T p q) ∧
      let P := ∑ i, A i
      X = x+p*P.1 ∧ Y = y+q*P.2.1 ∧ ∀ k < n, m k = r k + P.2.2 k

end VASS.Ordinary.Raw.Reward.Layers
