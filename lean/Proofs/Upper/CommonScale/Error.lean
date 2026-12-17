import Proofs.Upper.CommonScale.Depth

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel
variable {P R W K S Q T B A D L V U M E t r i j : ℕ}

theorem short (h : 2 ≤ S) (hz : P ≤ S) :
    16*(accuracy S * accuracy S)*P^5 ≤ S^137 := by
  have h₁ : 16 ≤ S^4 := (show 16 = (2:ℕ)^4 by decide).le.trans (Nat.pow_le_pow_left h _)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) (Nat.pow_le_pow_left hz _)).trans ?_
  unfold accuracy
  rw [← pow_add,← pow_add,← pow_add]

theorem Scale.small (h : Scale P R W S Q T) : S^139 ≤ 2^R :=
  (Nat.pow_le_pow_right (show 0 < S by have := h.positive;omega)
    (show 139 ≤ 150*(W+1) by omega)).trans h.low

theorem Scale.expense (h : Scale P R W S Q T) (hv : V ≤ S) (hu : U ≤ S^137) :
    V*U < 2^R := by
  have h₁ : S*S^137 = S^138 := by rw [mul_comm];exact (pow_succ _ _).symm
  have h₂ : S^138 < S^139 := by
    rw [show 139 = 138+1 by decide,pow_succ]
    have hp : 0 < S^138 := Nat.pow_pos (by have := h.positive;omega)
    exact (show S^138 < S^138*2 by omega).trans_le (Nat.mul_le_mul_left _ h.positive)
  exact ((Nat.mul_le_mul hv hu).trans h₁.le).trans_lt (h₂.trans_le h.small)

theorem Scale.loss (h : Scale P R W S Q (t*K))
    (hv : V ≤ S) (hd : D ≤ S) (ha : A ≤ S) :
    2*deviation t K D A V (accuracy S) ≤ Q := by
  have hs := h.positive
  have hp : 0 < S := by omega
  have h₀ : 4*S^43 ≤ S^64 := by
    have h₁ : 4 ≤ S^21 := (show 4 ≤ (2:ℕ)^21 by decide).trans (Nat.pow_le_pow_left hs _)
    exact (Nat.mul_le_mul_right _ h₁).trans (le_of_eq (pow_add S 21 43).symm)
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul h.ceiling (Nat.mul_le_mul hd ha)) hv
  let E := accuracy S
  apply Nat.le_of_mul_le_mul_right _ (show 0 < E from Nat.pow_pos hp)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 ((Nat.div_mul_le_self _ E).trans h₁)).trans
    (by rw [show 2*(2*(Q*S^40)*(S*S)*S) = Q*(4*S^43) by ring]
        exact Nat.mul_le_mul_left _ h₀)

theorem Scale.play (h : Scale P R W S Q (t*K))
    (hk : 0 < K) (hv : V ≤ S) (hd : D ≤ S) (ha : A ≤ S) (hu : U ≤ S^137) :
    deviation t K D A V (accuracy S) + A*U*V ≤ Q ∧
    t*D*(A*U) ≤ (t*K)*S^139 := by
  have h₁ : S*(S*S^137) = S^139 := by ring
  have h₂ : A*U*V ≤ S^139 := by
    rw [mul_comm _ V,← h₁]
    exact Nat.mul_le_mul hv (Nat.mul_le_mul ha hu)
  have h₃ : 2 ≤ S^128 := (show 2 ≤ (2:ℕ)^128 by decide).trans (Nat.pow_le_pow_left h.positive _)
  have h₄ := (Nat.mul_le_mul (h₂.trans h.small) h₃).trans h.affine
  have h₅ := h.loss hv hd ha
  refine ⟨by omega,?_⟩
  rw [mul_assoc t D,← h₁]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hk)
    (Nat.mul_le_mul hd (Nat.mul_le_mul ha hu))

end VASS.Ordinary.Raw.Terminal
