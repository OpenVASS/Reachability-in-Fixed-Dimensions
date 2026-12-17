import Statements.CommonGap
import Statements.Family

/-! Joint linear calculation for low-rank slots and ordered visits.
The integer exterior assignment retains its original right-hand
side. Central balances only use the homogeneous direction. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

variable {I J H X Y : Type} {U : I → Type} {d N P R W S Q T M B A l r : ℕ}
    {s c : I → ℕ} {F : Family I X J H U d s c} {x u h v : X → ℕ}
    [Fintype X]

def combine (T : ℕ) (u h : X → ℕ) (j : X) := u j + T*h j

structure Inner (V : Visits X Empty Y d l r) (h v : X → ℕ) (T S Q : ℕ)
    (n : Fin l → Fin r → ℕ) (z : Fin (l+1) → Stocking d) : Prop where
  sum : (∑ k, ∑ j, n k j) + (∑ k, ∑ i, z k i) ≤ S
  counts : ∀ k j, 1 ≤ n k j
  margins : ∀ k i, i ∈ V.active → 1 ≤ z k i
  start : ∀ i, read (V.left i) h = z 0 i
  finish : ∀ i, read (V.right i) h = z (Fin.last l) i
  balance : ∀ (k : Fin l) i, (z k.succ i : ℤ) = z k.castSucc i +
    ∑ j, (n k j : ℤ) * V.column k j i
  positive : ∀ j, 1 ≤ read (V.O j) h
  side : ∀ j, (T : ℤ) ≤ read (V.O j) v + Q

structure Answer (F : Family I X J H U d s c) (x u h : X → ℕ)
    (N R S T Q : ℕ) : Prop where
  size : ∑ i, h i ≤ S
  marked : Strict F.L F.mark h
  base : Bounded Q u
  small : ∀ a : X → ℤ, (∀ i, (a i).natAbs ≤ 2^N) → (read a u).natAbs ≤ Q
  exactRows : ∀ j, read (F.L j) (combine T u h) = read (F.L j) x
  ports : Bounded (portLimit R) (combine T u h)
  margin : ∀ j, (T : ℤ) ≤ read (F.mark j) (combine T u h) + Q
  intervals : ∀ i, ∃ n z, Inner (F.part i) h (combine T u h) T S Q n z

def TerminalAnswer : Prop :=
  ∀ {I J H X : Type} {U : I → Type} [Fintype I] [Fintype X] [Fintype J] [Fintype H]
    [∀ i, Fintype (U i)] {d : ℕ} {s c : I → ℕ} (F : Family I X J H U d s c)
    (M N P R W S T Q : ℕ) (x : X → ℕ) (w : X → ℝ)
    (n : (i : I) → Fin (s i) → Fin (c i) → ℝ)
    (z : (i : I) → Fin (s i+1) → Stock d) (r : ℝ) (E : I → ℝ),
    0 < N → F.extent ≤ N → M ≤ 2^N → 256*N*N ≤ P → Scale P R W S Q T →
    SmallReadings (2^(R+N)) F.L x →
    F.Valid M → F.Initialize → F.Separate w r → F.Design w n z r E →
    (∃ j, evaluate (F.mark j) w ≤ Family.exteriorBound
      (Fintype.card X) (Fintype.card J) (Fintype.card H) M r) ∨
    (∃ u h, Answer F x u h N R S T Q) ∨
    ∃ i, F.prices n z r E M i

end VASS.Ordinary.Raw.Terminal
