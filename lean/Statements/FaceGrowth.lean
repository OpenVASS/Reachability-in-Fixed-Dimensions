import Statements.PlanarTests
import Statements.MassRank

/-! Fast growth on the retained tests forces the entrance close to a
silent direction which is strictly positive on all omitted tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger

variable {d : ℕ}

def NearRay (K : Space d) (T R : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) :=
  ∃ h ∈ silentSpace K R, (∀ i, 2 * |x i - h i| < travel T p) ∧ ∀ i ∈ T \ R, 0 < h i

def FaceGrowth : Prop :=
  ∃ c, ∀ {d L t : ℕ} (H : Space d) (W T R S : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)), SmallSpace H L → R ⊆ T → S ⊆ R →
    Sufficient (silentSpace H W) S R → x ∈ silentSpace H W → Paid T x p → 1 ≤ t →
    (∀ i ∈ T \ R, t * travel T p ≤ x i) →
    mass S (x+p.sum) ≤ (elementary c (d+L) : ℝ) * mass S x ∨
      NearRay (silentSpace H W) T R x p

structure Held (K : Space d) (T R : Finset (Fin d)) (t : ℕ)
    (x : Stock d) (p : List (Stock d)) (b : Stock d) : Prop where
  direction : b ∈ silentSpace K R
  entrance : x - b ∈ K
  large : ∀ i ∈ T \ R, t * travel T p ≤ 4 * b i
  left : ∀ i ∈ T \ R, t * travel T p ≤ 4 * (x i - b i)
  paid : Paid T (x-b) p
  safe : FreeOrder (T \ R) (x-b) p

def HoldRay : Prop :=
  ∀ {d t : ℕ} (K : Space d) (T R : Finset (Fin d)) (x : Stock d) (p : List (Stock d)),
    x ∈ K → Paid T x p → 4 ≤ t → (∀ i ∈ T \ R, t * travel T p ≤ x i) →
    NearRay K T R x p → ∃ b, Held K T R t x p b

end VASS.Ordinary.Raw.Terminal.Redemption
