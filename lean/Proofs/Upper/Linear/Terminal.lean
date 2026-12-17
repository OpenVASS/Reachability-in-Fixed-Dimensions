import Proofs.Upper.Linear.Coefficients
import Proofs.Upper.Linear.Denominator
import Proofs.Upper.Linear.Strict

/-! Quantitative estimates (3) and (4) at the linear step of the joint
terminal calculation, given small signed dependencies. -/

namespace VASS.Linear

theorem Bounded.total {I : Type} [Fintype I] {b : ℕ} {x : I → ℕ} (h : Bounded b x) :
    (∑ i, x i) ≤ Fintype.card I*b := by
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => b) (fun i _ => h i))
  simp

theorem base_estimate : BaseEstimate := by
  intro I J _ _ _ A R B x hc hδ hx
  obtain ⟨u,hs,he,hu⟩ := affine_base_bound _ A x hδ
  refine ⟨u,hs,he,hu.total.trans ?_⟩
  have hi : Fintype.card I ≤ 2^B := by omega
  have hj : Fintype.card J ≤ 2^B := by omega
  have hb : (∑ j, (read (A j) x).natAbs) ≤ Fintype.card J*2^(R+B) :=
    Bounded.total (x := fun j => (read (A j) x).natAbs) hx
  apply le_trans (Nat.mul_le_mul hi (Nat.mul_le_mul
    (hb.trans (Nat.mul_le_mul_right _ hj)) (Nat.mul_le_mul_right _ hc)))
  simp only [← pow_add]
  exact le_of_eq (congrArg (fun n => (2 : ℕ)^n) (by omega))

theorem direction_estimate : DirectionEstimate := by
  intro I J _ A B x hi hδ hx hp
  obtain ⟨u,hu,he⟩ := hx.integral hp
  obtain ⟨v,hv,h,hb⟩ := hδ.rays.strict u hu
  refine ⟨v,hv,fun i => (h i).trans (he i),hb.total.trans ?_⟩
  apply le_trans (Nat.mul_le_mul hi (Nat.mul_le_mul_right _ hi))
  simp only [← pow_add]
  exact le_of_eq (congrArg (fun n => (2 : ℕ)^n) (by omega))

end VASS.Linear
