import Statements.MarkSchedule

/-! The inner exponent counts gap labels. The outer one counts mark types. Neither counts occurrences. -/

namespace VASS.Linear.Greedy.Marks

variable {X A I : Type} {mark : X → Finset A} {label : A → List X → I} {a : A}
    {k h n j r m b : ℕ} {w u v t : List X} {x : X} {gs hs : List (List X)}
    {S : Finset I} {D : Finset A}

def price (k m n : ℕ) := (2*k+4)^m*(n+1)

theorem price_ge (k m n : ℕ) : n+1 ≤ price k m n :=
  Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)

theorem price_mono (k n : ℕ) (h : j ≤ m) : price k j n ≤ price k m n :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem price_step (k m n : ℕ) :
    n+(2*k+1)*price k m n+1 ≤ price k (m+1) n := by
  have h := price_ge k m n
  have e : price k (m+1) n = (2*k+4)*price k m n := by
    unfold price
    rw [pow_succ',Nat.mul_assoc]
  rw [e,Nat.add_mul (2*k) 4,Nat.add_mul (2*k) 1]
  omega

theorem count_pos (k m h : ℕ) : 1 ≤ count k m h := by
  unfold count step
  exact Nat.succ_le_of_lt (pow_pos (by omega) _)

theorem count_step (k m h : ℕ) :
    count k m h + price k (m+1) (count k m h) ≤ count k m (h+1) := by
  have h₀ := count_pos k m h
  have h₁ : count k m h + 1 ≤ 2 * count k m h := by omega
  have h₂ := Nat.mul_le_mul_left ((2*k+4)^(m+1)) h₁
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2] at h₂
  rw [show count k m (h+1) = step k m * count k m h by unfold count; rw [pow_succ']]
  unfold step price
  rw [Nat.add_mul]
  omega

end VASS.Linear.Greedy.Marks
