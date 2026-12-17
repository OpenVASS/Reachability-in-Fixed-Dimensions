import Statements.Multiple
import Proofs.Upper.Aligned.Theorem
import Proofs.Upper.Strip.Wall

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}

open Linear Linear.Ordered Linear.Grouping

def area (i j : Fin d) (x y : Row d) := x i*y j - x j*y i

theorem area_bound (hx : ∀ l, (z₁ l).natAbs ≤ M) (hy : ∀ l, (z₂ l).natAbs ≤ M)
    (i j : Fin d) : (area i j z₁ z₂).natAbs ≤ M*M+M*M := by
  apply (Int.natAbs_sub_le ..).trans
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul (hx _) (hy _)) (Nat.mul_le_mul (hx _) (hy _))

theorem area_not_parallel (ha : liftRow z₁ ∈ cycleSpace G) (hb : liftRow z₂ ∈ cycleSpace G)
    (h : area i j z₁ z₂ ≠ 0) : ¬Parallel G i j := by
  intro hp
  have hm := (cycleSpace G).sub_mem ((cycleSpace G).smul_mem (z₁ i : ℝ) hb)
    ((cycleSpace G).smul_mem (z₂ i : ℝ) ha)
  have he := hp _ hm (by simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,liftRow];ring)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,liftRow] at he
  apply h
  unfold area
  rw [mul_comm (z₁ j)]
  exact_mod_cast he

theorem cramer (hg : cycleRank G ≤ 2) (hi : Live G i)
    (ha : liftRow z₁ ∈ cycleSpace G) (hb : liftRow z₂ ∈ cycleSpace G)
    (hc : liftRow z₃ ∈ cycleSpace G) (h : area i j z₁ z₂ ≠ 0) (l : Fin d) :
    area i j z₁ z₂ * z₃ l =
      area i j z₃ z₂ * z₁ l + area i j z₁ z₃ * z₂ l := by
  have h₁ := (cycleSpace G).smul_mem (area i j z₁ z₂ : ℝ) hc
  have h₂ := (cycleSpace G).add_mem ((cycleSpace G).smul_mem (area i j z₃ z₂ : ℝ) ha)
    ((cycleSpace G).smul_mem (area i j z₁ z₃ : ℝ) hb)
  have ht := separate hg hi.active (area_not_parallel ha hb h) h₁ h₂
    (by simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,liftRow,area]
        push_cast;ring)
    (by simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,liftRow,area]
        push_cast;ring)
  have he := congrFun ht l
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,liftRow] at he
  exact_mod_cast he

end VASS.Ordinary.Raw.Plane
