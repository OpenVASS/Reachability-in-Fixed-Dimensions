import Proofs.Upper.TimedPrices.Rows

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}

def cutPart (y : Constraint n I J → ℝ) (h : Fin (n+1)) (i : I) := y (.inl (h,i))
def feePart (y : Constraint n I J → ℝ) (j : J) := y (.inr j)

omit [Fintype K] in
theorem price_at (v : K → Step n I J) (y : Constraint n I J → ℝ) (k : K) :
    (y ᵥ* entries v) k = profit (cutPart y) (feePart y) (v k) := by
  simp only [vecMul,dotProduct,entries,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,profit,price,cutPart,feePart,
    Finset.sum_mul,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
  congr 1
  rw [Finset.sum_comm]
  simp [mul_ite,ite_mul]

theorem dual_slacks (v : K → Step n I J) (x : K → ℝ) (y : Constraint n I J → ℝ) :
    (lengths v - y ᵥ* entries v) ⬝ᵥ x =
      cost v x n - revenue v x (cutPart y) (feePart y) n := by
  rw [sub_dotProduct,full_cost]
  simp [dotProduct,revenue,price_at,mul_comm]

theorem primal_slacks (P : Job n I J) (v : K → Step n I J) (x : K → ℝ)
    (y : Constraint n I J → ℝ) :
    y ⬝ᵥ (entries v *ᵥ x - rhs P) =
      stockGap P v x (cutPart y) + feePart y ⬝ᵥ (P.budget - usage v x) := by
  simp only [stockGap,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    stock_slack,fee_slack,cutPart,feePart]
  rfl

theorem finite_certificate (hp : Plan P v x) (hl : ∀ z, Plan P v z → r ≤ cost v z n)
    (he : cost v x n ≤ r + η) :
    ∃ m a, Certificate P v x m a η := by
  have hf := (feasible_iff hp.legal).mpr hp
  obtain ⟨y,hy,hr,hg⟩ := Program.real_dual (entries v) (rhs P) (lengths v) r ⟨x,hf⟩
    (fun z hz => by rw [full_cost]; exact hl z ((feasible_iff hp.legal).mp hz))
  refine ⟨cutPart y,feePart y,fun _ _ => hy.1 _,fun _ => hy.1 _,fun k => ?_,?_⟩
  · rw [← price_at]
    exact hy.2 k
  have e := (hg x hf).1
  rw [dual_slacks,primal_slacks,full_cost] at e
  linarith only [hr,e,he]

end VASS.Linear.Timeline
