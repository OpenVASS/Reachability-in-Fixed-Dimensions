import Statements.Peel
import Proofs.Upper.Reward.Theorem

namespace VASS.Ordinary.Raw.Reward

open Chain Rounding
variable {d m L M N B D E F K T X H p q r : ℕ} {J : Journey d}
    {G W w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Chart d} {σ : ℤ} {z : Row d}
    {C : Fin m → List (Arc d)} {n : Fin m → ℕ} {x y : Config d}

namespace Peel

theorem division (hσ : σ.natAbs = 1) (hg : gain k σ J.word = (distance J : ℤ))
    (hw : 0 < gain k σ w) :
    ∃ N : ℕ, (effect J.word k - (N : ℤ)*effect w k).natAbs < (effect w k).natAbs := by
  let g := (gain k σ w).natAbs
  have hp : 0 < g := by unfold g;omega
  have h : gain k σ w = g := by unfold g;omega
  have h₁ := Nat.mod_lt (distance J) hp
  have h₂ := Nat.mod_add_div (distance J) g
  refine ⟨distance J / g,?_⟩
  rw [← one_mul (effect J.word k - _).natAbs,← hσ,← Int.natAbs_mul,
    mul_sub,mul_left_comm σ,← gain,← gain,hg,h,← gain_abs hσ,h]
  rw [← Nat.cast_mul,mul_comm (distance J / g),Int.natAbs_natCast]
  omega

end Peel
end VASS.Ordinary.Raw.Reward
