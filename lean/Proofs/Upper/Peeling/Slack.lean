import Proofs.Upper.Peeling.Level

namespace VASS.Ordinary.Raw.Reward.Layers.Peel

open Finset
variable {n k j p q T L M N X Y x y : ℕ} {d g : ℕ → ℤ}
    {m r z : ℕ → ℕ} {h : Trace} {P Q : Packet} {a b : ℤ}

def offset (T p X : ℕ) : ℤ := ((X/p : ℕ) : ℤ) - ((T+T : ℕ) : ℤ)

theorem weight (hp : 0 < p) (T X : ℕ) :
    ((T+T : ℕ) : ℤ) ≤ (X : ℤ) - p*offset T p X := by
  have h₁ := Nat.mul_div_le X p
  have h₂ := Nat.le_mul_of_pos_left (T+T) hp
  rw [offset,mul_sub,← Nat.cast_mul,← Nat.cast_mul]
  omega

theorem startup (hp : 0 < p) (hb : -((T+T : ℕ) : ℤ) ≤ b)
    (hN : N = (offset T p X+b).toNat) (hk : k = min N (offset T p X).toNat) :
    ∃ x, X = x + p*k ∧ x ≤ p*(T+T+T+T+2) := by
  have := Nat.zero_le (X/p)
  have hl : k ≤ X/p := by unfold offset at hk;omega
  have hu : X/p+1 ≤ k+(T+T+T+T+2) := by unfold offset at hk hN;omega
  have h₁ := (Nat.mul_le_mul_left p hl).trans (Nat.mul_div_le _ _)
  have h₂ := (Nat.lt_mul_div_succ X hp).trans_le (Nat.mul_le_mul_left p hu)
  rw [mul_add p k] at h₂
  exact ⟨X-p*k,by omega,by omega⟩

theorem paid {v : ℤ} (hp : 0 < p)
    (hk : k = 0 ∨ (k : ℤ) ≤ offset T p X+v) :
    min (T : ℤ) (left p X v) ≤ left p X v - p*k := by
  rcases hk with rfl|hk
  · simp
  apply (min_le_left ..).trans
  have h := mul_le_mul_of_nonneg_left hk (Int.natCast_nonneg p)
  rw [mul_add] at h
  have := weight hp T X
  unfold left;omega

theorem peer (hN : N = (a+b).toNat) {v : ℤ} (hk : k = min N (a+v).toNat) :
    N-k = min N (b-v).toNat := by omega

theorem covers {v : ℤ} (hp : 0 < p)
    (hk : k = min N (offset T p X+v).toNat) :
    min (T : ℤ) (left p X v) ≤ left p X v - p*k :=
  paid hp (by omega)

end VASS.Ordinary.Raw.Reward.Layers.Peel
