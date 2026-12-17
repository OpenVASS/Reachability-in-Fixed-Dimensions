import Statements.MassRank

/-! Omission with a strict decrease in projected rank. Each piece carries
its own entrance in the movement space and a budget for all omitted tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger

inductive RankEases {d : ℕ} (K : Space d) (T : Finset (Fin d)) :
    Stock d → List (Stock d) → ℕ → Prop
  | nil (x) : x ∈ K → RankEases K T x [] 0
  | cons {x p q n R} : p ≠ [] → R ⊂ T → rankOn K R < rankOn K T →
      x ∈ K → (∀ z ∈ p, z ∈ K) → FreeOrder (T \ R) x p → Paid R x p →
      RankEases K T (x+p.sum) q n → RankEases K T x (p++q) (n+1)

def RankOmit : Prop :=
  ∃ c, ∀ {d L : ℕ} (H : Space d) (W T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (A : ℝ) (F : ℕ),
    SmallSpace H L → 0 < rankOn (silentSpace H W) T → x ∈ silentSpace H W →
    (∀ z ∈ p, z ∈ silentSpace H W) → 0 ≤ A → Paid T x p → Ledger.Floor T x p A →
    travel T p ≤ F*A →
    ∃ n ≤ 2*(elementary c (d+L)+1)*F+1, RankEases (silentSpace H W) T x p n

end VASS.Ordinary.Raw.Terminal.Redemption
