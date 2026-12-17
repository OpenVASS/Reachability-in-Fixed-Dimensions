import Proofs.Upper.Multiple.Minor

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}

open Linear Linear.Ordered

def detSize (M : ℕ) := M*M + M*M

theorem relation (hg : cycleRank G ≤ 2) (hi : Live G i)
    (ha : liftRow z₁ ∈ cycleSpace G) (hb : liftRow z₂ ∈ cycleSpace G)
    (hc : liftRow z₃ ∈ cycleSpace G) (h : area i j z₁ z₂ ≠ 0)
    (h₁ : ∀ l, (z₁ l).natAbs ≤ M) (h₂ : ∀ l, (z₂ l).natAbs ≤ M)
    (h₃ : ∀ l, (z₃ l).natAbs ≤ M) :
    ∃ (D : ℕ) (A C : ℤ), 0 < D ∧ D ≤ detSize M ∧ A.natAbs ≤ detSize M ∧
      C.natAbs ≤ detSize M ∧ ∀ l, (D : ℤ)*z₃ l = A*z₁ l + C*z₂ l := by
  let δ := area i j z₁ z₂
  have hd : δ ≠ 0 := h
  have he : δ.sign * δ = (δ.natAbs : ℤ) := by
    rcases lt_or_gt_of_ne hd with h|h
    · rw [Int.sign_eq_neg_one_of_neg h,neg_one_mul];omega
    · rw [Int.sign_eq_one_of_pos h,one_mul];omega
  refine ⟨δ.natAbs,δ.sign * area i j z₃ z₂,δ.sign * area i j z₁ z₃,
    by omega,area_bound h₁ h₂ i j,?_,?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_sign,if_neg hd,one_mul];exact area_bound h₃ h₂ _ _
  · rw [Int.natAbs_mul,Int.natAbs_sign,if_neg hd,one_mul];exact area_bound h₁ h₃ _ _
  · intro l
    rw [← he,mul_assoc,show δ * z₃ l = _ from cramer hg hi ha hb hc h l]
    ring

end VASS.Ordinary.Raw.Plane
