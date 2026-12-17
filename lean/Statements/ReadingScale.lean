import Statements.ReadingRules

/-! The band scale, the fraction used for the advance and the initial
face width are chosen before the height test. The denominator depends
on discrete size data and not on the value of the stock floor. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

def loanSize (D M : ℕ) := 4*D*(2*M+1)
def riseSize (D M F : ℕ) := loanSize D M * F + 1
def faceSize (d D M F H : ℕ) := D * (4*H+1) * riseSize D M F ^ d

structure Tuning (d D M F H : ℕ) (A α : ℝ) (s : ℕ → ℝ) : Prop where
  nonneg : 0 ≤ α
  small : α ≤ 1
  loan : α * (((2*M+1:ℕ):ℝ)*A) ≤ A / D / 4
  first : s 0 = A / faceSize d D M F H
  feasible : ∀ j, 0 ≤ s j
  increasing : Monotone s
  width : ∀ j ≤ d, s j ≤ A / D
  charge : ∀ j ≤ d, (H:ℝ)*s j ≤ A / D / 4
  next : ∀ j, (F:ℝ)*s j ≤ α * s (j+1)

def ReadingScale : Prop :=
  ∀ d D M F H : ℕ, 1 ≤ D → 1 ≤ faceSize d D M F H ∧
    ∀ A : ℝ, 0 ≤ A → ∃ α s, Tuning d D M F H A α s

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
