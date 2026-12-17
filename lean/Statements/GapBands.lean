import Statements.FundedFragments

/-! RR (4)–(5) and §4.2. Use d+1 bands even when some
coordinates are untested. The variation cutoff and all ratios
are chosen before any fragment or supporting interval. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d : ℕ}

structure Thresholds where
  high : ℕ → ℝ
  supply : ℕ → ℝ
  small : ℕ → ℕ → ℝ

structure Thresholds.Valid (B : Thresholds) (d C L : ℕ) (U H : ℝ) : Prop where
  pos : 0 < U
  cost : U ≤ (L:ℝ) * B.high (d+1)
  decreasing : Antitone B.high
  positive : ∀ n, 0 < B.high n
  below : ∀ n, B.high n ≤ H
  unit : ∀ n, B.high n ≤ U
  part : ∀ n, 0 < B.supply n ∧ B.supply n ≤ 1 ∧ B.supply n * U ≤ B.high n / 4
  increasing : ∀ n, Monotone (B.small n)
  low : ∀ n, 0 < B.small n 0 ∧ B.small n 0 < H
  gap : ∀ n, (d:ℝ) * B.high (n+1) ≤ B.small n 0
  affordable : ∀ n j, j ≤ d+1 → (C:ℝ) * B.small n j ≤ B.high n
  peak : ∀ n j, j ≤ d → (C:ℝ) * B.small n j ≤ B.supply n * B.small n (j+1)

def GapBands : Prop :=
  ∃ e, ∀ (d C W : ℕ) (U H : ℝ), 1 ≤ C → 0 < U → U ≤ (W:ℝ)*H →
    ∃ B : Thresholds, B.Valid d C (elementary e (d+C+W)) U H

def EmptyBand : Prop :=
  ∀ {d : ℕ} (T : Finset (Fin d)) (f : Fin d → ℕ → Prop),
    (∀ i ∈ T, ∀ j k, j ≤ k → f i k → f i j) →
    ∃ j ≤ d, ∀ i ∈ T, f i j → f i (j+1)

def OpeningBand : Prop :=
  ∀ {d C L : ℕ} (B : Thresholds) (T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (U H : ℝ),
    B.Valid d C L U H → H ≤ mass T x → travel T p ≤ B.high (d+1) →
    ∃ n ≤ d, ∃ R ⊂ T, mass R x ≤ B.small n 0 ∧
      (∀ i ∈ T \ R, B.high n ≤ x i) ∧ FreeOrder (T \ R) x p

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
