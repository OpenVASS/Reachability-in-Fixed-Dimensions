import Statements.BinaryPath
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic

/-! A packet contributes two entrance stocks in units of the
opposite transfers and a count at each position. The eight keys
are the two endpoint bits and the choice of one of two traces.
The number of eligible positions can be much larger. -/

namespace VASS.Ordinary.Raw.Reward.Layers

abbrev Packet := ℕ × ℕ × (ℕ → ℕ)
abbrev Key := Bool × Bool × Bool

def horizontal (h : Trace) : Packet := ((h 0).toNat,(!h 0).toNat,jump h)

def load (P : Packet) := P.1 + P.2.1

def Limited (n B : ℕ) (P : Packet) :=
  load P ≤ B ∧ ∀ j < n, P.2.2 j ≤ B

def Inside (n : ℕ) (d : ℕ → ℤ) (P : Packet) :=
  ∀ j ≤ n, -(P.1 : ℤ) ≤ score d P.2.2 j ∧ score d P.2.2 j ≤ (P.2.1 : ℤ)

def Profile (n : ℕ) (d g : ℕ → ℤ) (L : ℕ) (P : Packet) :=
  (∃ h, Follows n d h ∧ P = horizontal h) ∨
  (Inside n d P ∧ Limited n 1 P ∧ load P = 0 ∧
    -(L : ℤ) ≤ score g P.2.2 n ∧ score g P.2.2 n ≤ 0)

def Admissible (n : ℕ) (d g : ℕ → ℤ) (L : ℕ) (P : Packet) :=
  Inside n d P ∧ Limited n 1 P ∧ Safe n g L P.2.2

def Coincide (n : ℕ) (d : ℕ → ℤ) (P Q : Packet) :=
  P.1 = Q.1 ∧ P.2.1 = Q.2.1 ∧ score d P.2.2 n = score d Q.2.2 n

def span (n L : ℕ) := n*L+n*L+L

def ProfileReduction : Prop :=
  ∀ {I : Type} [Fintype I] (n L : ℕ) (d g : ℕ → ℤ) (A : I → Packet),
    (∀ j < n, (g j).natAbs ≤ L) → (∀ i, Profile n d g L (A i)) →
    let P := ∑ i, A i
    ((surplus (span n L) + load P*L : ℕ) : ℤ) < score g P.2.2 n →
    ∃ (F : Packet) (S : Key → Packet) (z : Key → ℕ),
      Inside n d F ∧ Limited n (exceptions (span n L)) F ∧
      (∀ k, Admissible n d g L (S k)) ∧ (∑ k, z k) ≤ load P ∧
      let Q := F + ∑ k, z k • S k
      Coincide n d Q P ∧ score g Q.2.2 n = score g P.2.2 n

end VASS.Ordinary.Raw.Reward.Layers
