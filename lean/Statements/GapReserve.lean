import Statements.FaceGrowth
import Statements.SpareEases

/-! A gap among the stock levels yields a silent reserve without a
growth assumption. Shrinking the retained set preserves the rank drop. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger

def GapReserve : Prop :=
  ∃ c, ∀ {d L u : ℕ} (H : Space d) (W T R : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)), SmallSpace H L → R ⊆ T → x ∈ silentSpace H W →
    Paid T x p → 1 ≤ u →
    (∀ i ∈ T \ R, ((elementary c (d+L)+1)*u : ℕ) * travel T p ≤ x i) →
    ∃ S ⊆ R, ∃ b, Held (silentSpace H W) T S (4*u) x p b

inductive HeldEases {d : ℕ} (K : Space d) (T : Finset (Fin d)) (u : ℕ) :
    Stock d → List (Stock d) → ℕ → Prop
  | nil (x) : x ∈ K → HeldEases K T u x [] 0
  | cons {x p q n R} : p ≠ [] → R ⊂ T → rankOn K R < rankOn K T →
      x ∈ K → (∀ z ∈ p, z ∈ K) → FreeOrder (T \ R) x p →
      ((p.length = 1 ∧ R = ∅) ∨ ∃ b, Held K T R (4*u) x p b) → Paid R x p →
      HeldEases K T u (x+p.sum) q n → HeldEases K T u x (p++q) (n+1)

def ReservePieces : Prop :=
  ∃ c, ∀ {d L u t n : ℕ} (H : Space d) (W T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)), SmallSpace H L → 1 ≤ u → (elementary c (d+L)+1)*u ≤ t →
    SpareEases (silentSpace H W) T t x p n → HeldEases (silentSpace H W) T u x p n

end VASS.Ordinary.Raw.Terminal.Redemption
