import Statements.Peel

namespace VASS.Ordinary.Raw.Reward

open Chain Rounding
variable {d m L M N B D E F K T X H p q r : ℕ} {J : Journey d}
    {G W w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Chart d} {σ : ℤ} {z : Row d}
    {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y : Config d}

namespace Peel

def norm (H L : ℕ) := H+(H+2)*(L*L)

theorem protect (h : ((y.stock i : ℤ)-x.stock i-(N : ℤ)*z i).natAbs ≤ X*H)
    (hi : z i < 0) (hp : 0 < p) (hn : p ≤ N - X*(H+2)) :
    (y.stock i : ℤ)+2*(X : ℤ) ≤ x.stock i + (p : ℤ)*z i := by
  have ht : X*H+2*X ≤ N-p := by
    rw [mul_add,mul_comm X 2] at hn
    omega
  have he := Int.mul_le_mul_of_nonneg_left (show z i ≤ -1 by omega)
    (show (0 : ℤ) ≤ (N : ℤ)-p by omega)
  rw [mul_neg_one,sub_mul] at he
  omega

theorem cap (hz : ∀ i, (z i).natAbs ≤ L*L)
    (he : ∀ i, ((y.stock i : ℤ)-x.stock i-(N : ℤ)*z i).natAbs ≤ X*H) :
    ∃ M : ℕ, (∀ i, ((y.stock i : ℤ)-x.stock i-(M : ℤ)*z i).natAbs ≤ X*norm H L) ∧
      ∀ p ≤ M, Keeps x y z p X := by
  let M := N-X*(H+2)
  refine ⟨M,fun i => ?_,fun p hp i hi => ?_⟩
  · have h : N-M ≤ X*(H+2) := by unfold M;omega
    have h₁ : (((N : ℤ)-M)*z i).natAbs ≤ X*(H+2)*(L*L) := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (by unfold M;omega) (hz i)
    rw [norm,mul_add X,← mul_assoc X]
    rw [sub_mul] at h₁
    have := he i
    omega
  · rcases Nat.eq_zero_or_pos p with h|h
    · exact .inl h
    · exact .inr (protect (he i) hi h hp)

end Peel
end VASS.Ordinary.Raw.Reward
