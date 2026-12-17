import Proofs.Upper.DeletionPotential.Change

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d k l L B C D H M R E s : ℕ} {I J K O P : Type}
  {t : K → Term d I J} {Q : K → Query d J}
  {A : K → O → Arc d → ℤ} {U : K → P → Arc d → ℤ}
  {e y z : K → Holding d} {f g w : K → List (Arc d)} {b θ : ℝ}
variable {m : K → ℕ} {q : ℕ}

theorem potential_arith {x y z u v w r : ℕ} {a c : ℝ} (h : 0 ≤ θ)
    (hx : y ≤ x + z) (hu : u ≤ v + w) (hc : θ * (r*z+w : ℕ) ≤ c) :
    a + θ * ((r:ℝ) * y - v) ≤ a + c + θ * ((r:ℝ) * x - u) := by
  have hx' : (y:ℝ) ≤ x + (z:ℝ) := by exact_mod_cast hx
  have hu' : (u:ℝ) ≤ v + (w:ℝ) := by exact_mod_cast hu
  push_cast at hc
  linarith [mul_le_mul_of_nonneg_left hx' (mul_nonneg h (Nat.cast_nonneg (α:=ℝ) r)),
    mul_le_mul_of_nonneg_left hu' h]

theorem potential_step : PotentialStep := by
  intro d I J K O P iI iK iO iP t A U B C D L θ m e y f hθ hl hc hs he hd
  obtain ⟨z,g,hr,hp,_,hpaid⟩ := paid_deletion t A U B C D L θ e y f hθ hl hs he hd
  obtain ⟨hn,hj⟩ := reduce_size hr hp ((Nat.mul_le_mul_left _ hl).trans hc)
  have split : ∀ a, (words z a ++ g a).Perm (words e a) := fun a => (hr a).split
  have hg := gain_split t m split
  refine ⟨z,g,hr,active_revise hr,hn,hj,?_,?_⟩
  · rw [hg]
    exact le_add_of_nonneg_right ((mul_nonneg hθ (Nat.cast_nonneg _)).trans hpaid)
  · rw [potential,potential,hg]
    exact potential_arith hθ (target_split A split) (local_split U split) hpaid

end VASS.Ordinary.Travel.Pricing.Shorten
