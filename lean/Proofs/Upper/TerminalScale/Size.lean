import Statements.TerminalScale
import Proofs.Upper.Reported.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel

variable {d h l s k K a b c M N P R W S Q T D E m : ℕ}

namespace Resources

theorem pow_bound {i j : ℕ} (a : ℕ) (b : ℕ)
    (ha : a ≤ M^i) (hb : b ≤ M^j) : a*b ≤ M^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

theorem grow {i : ℕ} (h : 2 ≤ M) (x : ℕ) (hx : x ≤ M^i) : x+1 ≤ M^(i+1) := by
  have hp : 0 < M^i := Nat.pow_pos (by omega)
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ h)
  omega

theorem threshold (h : 2 ≤ M) : Lineup.threshold M ≤ M^126 := by
  have hpow {i : ℕ} : 2^i ≤ M^i := Nat.pow_le_pow_left h _
  have h₁ : M+1 ≤ M^2 := grow (i := 1) h _ (by simp)
  have h₂ : ticketSize M ≤ M^4 :=
    (Nat.pow_le_pow_left h₁ 2).trans (pow_mul M 2 2).symm.le
  have h₃ : scanSize (ticketSize M) ≤ M^15 :=
    (Nat.pow_le_pow_left (grow h _ h₂) 3).trans (pow_mul M 5 3).symm.le
  have h₄ : Panel.room M ≤ M^18 := pow_bound _ _ (hpow (i := 3)) h₃
  have h₅ : Panel.room M ^ 3 ≤ M^54 :=
    (Nat.pow_le_pow_left h₄ 3).trans (pow_mul M 18 3).symm.le
  have h₆ : Lineup.volume M ≤ M^59 := pow_bound _ _ (hpow (i := 5)) h₅
  exact pow_bound _ _ (pow_bound _ _ (hpow (i := 8)) h₆) h₆

end Resources
end VASS.Ordinary.Raw.Terminal
