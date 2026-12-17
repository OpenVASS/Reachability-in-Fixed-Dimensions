import Proofs.Upper.Mixed.Count

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

open Bounds

def factor (L : ℕ) := L * (2 + 2*(radius L*L) + 1)

theorem size : ∃ c, ∀ L, count L ≤ elementary c L ∧ factor L ≤ elementary c L := by
  have h := elementary_start (id : ℕ → ℕ)
  have h₂ := Within.const (B := elementaryFamily id) 2
  have h₁ := Within.const (B := elementaryFamily id) 1
  have hn := (h₂.mul (h.mul h)).add h₁
  have hs := ((h.add (hn.mul h)).add h).mul h
  have hm := hs.mul hs
  have hb := hm.mul h
  exact ((h.mul ((h.mul hb).add ((hm.add h₁).mul hm))).add h₁).pair
    (h.mul ((h₂.add (h₂.mul hb)).add h₁))

theorem width_bound (B C : ℕ) : Store.width (B+C) ≤ (B+1)*(2+2*C+1) := by
  unfold Store.width
  rw [Nat.succ_mul B,mul_add B,mul_add B]
  omega

theorem length (hl : G.length ≤ L) (h : factor L ≤ M) :
    (trim G x i (B+radius L*L)).length ≤ (B+1)*M := by
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  unfold factor trim
  rw [mul_left_comm (B+1)]
  exact (List.length_filter_le ..).trans ((Store.length_bound ..).trans
    (Nat.mul_le_mul hl (width_bound ..)))

end VASS.Ordinary.Raw.Exchange
