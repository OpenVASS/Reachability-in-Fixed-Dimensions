import Statements.SideFloor

/-! The width of a low region is fixed across the whole word. A change
of the low face costs at least twice that width in physical variation. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger

structure LowFace {d : ℕ} (K : Space d) (T S : Finset (Fin d))
    (x : Stock d) (B : ℝ) : Prop where
  subset : S ⊆ T
  rank : rankOn K S + 1 = rankOn K T
  positive : ∃ b ∈ silentSpace K S, ∀ i ∈ T \ S, 0 < b i
  low : mass S x ≤ B

def LowPiece : Prop :=
  ∃ c, ∀ {d L u t F : ℕ} (H : Space d) (W T R : Finset (Fin d))
    (x : Stock d) (p : List (Stock d)) (B : ℝ),
    let K := silentSpace H W
    SmallSpace H L → R ⊂ T → x ∈ K → Paid T x p → 1 ≤ u → 1 ≤ F →
    elementary c (d+L)*u*F ≤ t → mass T x ≤ F*B →
    (∀ i ∈ T \ R, t * travel T p ≤ x i) →
    travel T p ≤ B ∧ ∃ S ⊆ R, ∃ b, Held K T S (4*u) x p b ∧
      (∀ i ∈ T \ S, x i ≤ 4 * b i ∧ x i ≤ 4 * (x i - b i)) ∧
      (S.Nonempty → ∀ i ∈ T \ S, 0 < b i) ∧
      ∀ v, v <+: p → mass S (x+v.sum) ≤ B

def LowSeparation : Prop :=
  ∃ c, ∀ {d L : ℕ} (H : Space d) (W T S : Finset (Fin d))
    (x : Stock d) (B : ℝ),
    let K := silentSpace H W
    let C := (elementary c (d+L) : ℝ) + 1
    SmallSpace H L → x ∈ K → (∀ i ∈ T, 0 ≤ x i) → 4*C*B ≤ mass T x →
    LowFace K T S x B →
      (∀ i ∈ T \ S, 3*B ≤ x i) ∧
      (∀ (S' : Finset (Fin d)) (y : Stock d), (∀ i ∈ T, 0 ≤ y i) →
        LowFace K T S' y B → S ≠ S' →
        ∃ i ∈ T \ S, i ∈ S' ∧ 2*B ≤ x i - y i) ∧
      ∀ (S' : Finset (Fin d)) (p : List (Stock d)), Paid T x p →
        LowFace K T S' (x+p.sum) B → S ≠ S' → 2*B ≤ travel T p

end VASS.Ordinary.Raw.Terminal.Redemption
