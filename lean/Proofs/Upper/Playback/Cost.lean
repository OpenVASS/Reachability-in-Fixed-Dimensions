import Proofs.Upper.Playback.Weight

namespace VASS.Ordinary.Travel.ReturnBits

open Raw.Chain

variable {d L V M E i j a b k B Z H : ℕ}

theorem cost (he : 1 ≤ E) (hz : 1 ≤ Z) (hv : V ≤ Z)
    (hp : pieceSize d L V M ≤ Z) (hc : coverSize d L V M ≤ Z) :
    let A := 16*(E*E)*Z^5
    multiplier d L V M E ≤ A ∧ pieceSize d L V M + returnSize d L V M E ≤ A := by
  let u := E*Z
  let r := u*Z
  have h₁ : Z ≤ u := Nat.le_mul_of_pos_left _ he
  have h₂ : u ≤ r := Nat.le_mul_of_pos_right _ hz
  have h₃ : r ≤ Z*r := Nat.le_mul_of_pos_left _ hz
  have hr : 1 ≤ r := (hz.trans h₁).trans h₂
  have ha : repeats d L V M E ≤ 2*u := by
    have hh : E*coverSize d L V M ≤ u := Nat.mul_le_mul_left _ hc
    unfold repeats
    omega
  have hb : roundSize d L V M E ≤ 3*r := by
    have hh := Nat.mul_le_mul ha hp
    rw [mul_assoc] at hh
    change repeats d L V M E * pieceSize d L V M ≤ 2*r at hh
    unfold roundSize
    omega
  have hd : rounds d L V M E ≤ 4*(Z*r) := by
    have hh := Nat.mul_le_mul hv hb
    rw [Nat.mul_left_comm Z 3] at hh
    unfold rounds
    omega
  let y := E*E*Z^5
  have hj : multiplier d L V M E ≤ 12*y :=
    (Nat.mul_le_mul hd (show repeats d L V M E ≤ 3*r by omega)).trans
      (le_of_eq (by unfold y r u;ring))
  have hk : returnSize d L V M E ≤ 12*y :=
    (Nat.mul_le_mul hd hb).trans (le_of_eq (by unfold y r u;ring))
  have hm : Z ≤ y := calc
    Z ≤ Z^5 := by simpa using Nat.pow_le_pow_right hz (show 1 ≤ 5 by decide)
    _ ≤ y := Nat.le_mul_of_pos_left _ (Nat.mul_pos he he)
  change _ ≤ 16*(E*E)*Z^5 ∧ _ ≤ 16*(E*E)*Z^5
  rw [mul_assoc]
  change _ ≤ 16*y ∧ _ ≤ 16*y
  omega

end VASS.Ordinary.Travel.ReturnBits
