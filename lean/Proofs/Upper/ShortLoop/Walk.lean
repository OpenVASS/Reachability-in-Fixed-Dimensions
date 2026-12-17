import Statements.ShortLoop
import Proofs.Upper.Access.Cycles
import Proofs.Upper.Reward.Slope

namespace VASS.Ordinary.Raw.Reward

open Journey
variable {d L M N B D E F t n p q r : ℕ} {J : Journey d}
    {G H w u v c : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {a b x y σ : ℤ}

namespace Join

variable {e : List (Arc d)} {A C m : ℕ}

def bundle (u v c e : List (Arc d)) (A C m : ℕ) :=
  copies u A ++ c ++ copies v C ++ e ++ copies (c++e) (m-1)

theorem walk (hu : Walk G p u p) (hv : Walk G q v q)
    (hc : Walk G p c q) (he : Walk G q e p) :
    Walk G p (bundle u v c e A C m) p :=
  ((((hu.copies _).append hc).append (hv.copies _)).append he).append ((hc.append he).copies _)

theorem length (hu : u.length ≤ L) (hv : v.length ≤ L)
    (hc : c.length ≤ L) (he : e.length ≤ L) (hm : 0 < m) :
    (bundle u v c e A C m).length ≤ (A+C+m)*(L+L) := by
  simp only [bundle,List.length_append,copies_length]
  have h₁ := Nat.mul_le_mul_left A hu
  have h₂ := Nat.mul_le_mul_left C hv
  have h₃ := Nat.mul_le_mul_left (m-1) (Nat.add_le_add hc he)
  rw [Nat.sub_mul m 1 (L+L),one_mul] at h₃
  rw [add_mul,add_mul,mul_add A,mul_add C]
  have := Nat.le_mul_of_pos_left (L+L) hm
  omega

theorem motion (hm : 0 < m) :
    effect (bundle u v c e A C m) i = (A : ℤ)*effect u i + (C : ℤ)*effect v i +
      (m : ℤ)*effect (c++e) i := by
  simp only [bundle,effect_append,effect_copies,Nat.cast_sub hm,Nat.cast_one]
  ring

theorem earns (hm : 0 < m) :
    gain k σ (bundle u v c e A C m) = (A : ℤ)*gain k σ u + (C : ℤ)*gain k σ v +
      (m : ℤ)*gain k σ (c++e) := by
  simp only [gain,motion hm]
  ring

end Join
end VASS.Ordinary.Raw.Reward
