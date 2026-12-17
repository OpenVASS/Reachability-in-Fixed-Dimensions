import Statements.ExactExchange

/-! One level of the work stocks. A switch is allowed only in
the stated direction. A constant bit is always allowed. -/

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset

abbrev Trace := ℕ → Bool

def value (h : Trace) (k : ℕ) : ℤ := (h k).toNat

def jump (h : Trace) (k : ℕ) : ℕ := if h (k+1) = h k then 0 else 1

def score (g : ℕ → ℤ) (m : ℕ → ℕ) (k : ℕ) :=
  ∑ j ∈ range k, (m j : ℤ)*g j

def Follows (n : ℕ) (d : ℕ → ℤ) (h : Trace) :=
  ∀ j < n, h (j+1) ≠ h j → value h (j+1) = value h j + d j

def Same (n : ℕ) (d : ℕ → ℤ) (h h' : Trace) :=
  Follows n d h' ∧ h' 0 = h 0 ∧ h' n = h n

def Safe (n : ℕ) (g : ℕ → ℤ) (L : ℕ) (m : ℕ → ℕ) :=
  ∀ p q, p ≤ q → q ≤ n → score g m p ≤ score g m q + L

def BinaryChoice : Prop :=
  ∀ (n L : ℕ) (d g : ℕ → ℤ), (∀ j < n, (g j).natAbs ≤ L) →
    ∃ high low : Bool → Bool → Trace, ∀ h : Trace, Follows n d h →
      let a := high (h 0) (h n)
      let b := low (h 0) (h n)
      Same n d h a ∧ Safe n g L (jump a) ∧ score g (jump h) n ≤ score g (jump a) n ∧
      Same n d h b ∧ Safe n g L (jump b) ∧ score g (jump b) n ≤ L

end VASS.Ordinary.Raw.Reward.Layers
