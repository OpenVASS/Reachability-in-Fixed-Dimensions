import Statements.RankEases

/-! Omission with a multiplicative reserve. Outside the isolated pivots,
every omitted coordinate covers the chosen multiple of total travel. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger

inductive SpareEases {d : ℕ} (K : Space d) (T : Finset (Fin d)) (t : ℕ) :
    Stock d → List (Stock d) → ℕ → Prop
  | nil (x) : x ∈ K → SpareEases K T t x [] 0
  | cons {x p q n R} : p ≠ [] → R ⊂ T → rankOn K R < rankOn K T →
      x ∈ K → (∀ z ∈ p, z ∈ K) → FreeOrder (T \ R) x p →
      ((p.length = 1 ∧ R = ∅) ∨ ((∀ i ∈ T \ R, t * travel T p ≤ x i) ∧
        (∀ i ∈ R, x i < t * travel T p))) → Paid R x p →
      SpareEases K T t (x+p.sum) q n → SpareEases K T t x (p++q) (n+1)

def SpareOmit : Prop :=
  ∃ c, ∀ {d L : ℕ} (H : Space d) (W T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (A : ℝ) (F t : ℕ),
    1 ≤ t → SmallSpace H L → 0 < rankOn (silentSpace H W) T → x ∈ silentSpace H W →
    (∀ z ∈ p, z ∈ silentSpace H W) → 0 ≤ A → Paid T x p → Ledger.Floor T x p A →
    travel T p ≤ F*A →
    ∃ n ≤ 2*((elementary c (d+L)+1)*t)*F+1, SpareEases (silentSpace H W) T t x p n

end VASS.Ordinary.Raw.Terminal.Redemption
