import Statements.LogInventory
import Proofs.Upper.Gap.Estimates
import Proofs.Upper.LogTraversal.Theorem

namespace VASS.Ordinary.Raw.Logarithmic

open Rounding Chain
variable {d k b U R K L N M B m : ℕ} {G T W w u v : List (Arc d)}
    {x y z a c : Config d} {i l : Fin d} {S : Finset (Fin d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {J : Journey d} {A E : End d} {P : Sheet d}

theorem total_bound (h : Linear.Bounded B n) (hs : single C ≤ k) : total C n ≤ B*k := by
  apply le_trans _ (Nat.mul_le_mul_left _ hs)
  rw [single,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (h i)

theorem bits (h : Linear.Bounded (portLimit R) n) (hs : single C ≤ k) :
    ∃ m, m ≤ R+R+k ∧ total C n ≤ 2^m ∧ 2^m ≤ 2*(total C n + 1) := by
  have h₁ : total C n ≤ 2^(R+R+k) := by
    rw [pow_add]
    exact (total_bound h hs).trans (Nat.mul_le_mul (Gap.exp_mono (by omega)) (Gap.exp k))
  have he : ∃ m : ℕ, total C n ≤ 2^m := ⟨_,h₁⟩
  refine ⟨Nat.find he,Nat.find_min' he h₁,Nat.find_spec he,?_⟩
  by_cases hh : Nat.find he = 0
  · rw [hh,pow_zero];omega
  have hh' := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
  rw [show Nat.find he = Nat.find he - 1 + 1 by omega,pow_succ]
  omega

theorem tours (h : m ≤ R+R+k) :
    2*endFactor b + Dyadic.count (Dyadic.grain k (4*U)) m*k ≤ (R+1)*rate k b U := by
  let p := Dyadic.grain k (4*U)
  have hm : m+1 ≤ (R+1)*(k+3) := by rw [Nat.succ_mul,mul_add];omega
  have hw := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p hm))
  have he : 2*endFactor b ≤ (R+1)*(2*endFactor b) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  apply le_trans (Nat.add_le_add he hw)
  change (R+1)*(2*endFactor b)+2*((R+1)*(k+3)*p)*k ≤ (R+1)*(2*endFactor b+2*((k+3)*p)*k+1)
  rw [show (R+1)*(2*endFactor b)+2*((R+1)*(k+3)*p)*k =
    (R+1)*(2*endFactor b+2*((k+3)*p)*k) by ring]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem budget {x y a c : ℕ} (he : N + overhead k b U ≤ U*(x+y))
    (hx : x ≤ a+endFactor b*k) (hy : y ≤ c+endFactor b*k)
    (hm : 2^m ≤ 2*(N+1)) : 2^m ≤ 4*U*max a c := by
  have h₁ : x+y ≤ 2*max a c + 2*(endFactor b*k) := by omega
  have h₂ := he.trans (Nat.mul_le_mul_left _ h₁)
  rw [overhead,mul_add] at h₂
  rw [show 4*U*max a c = 2*(U*(2*max a c)) by ring]
  omega

end VASS.Ordinary.Raw.Logarithmic
