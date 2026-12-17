import Proofs.Upper.FLDual.Weights
import Proofs.Upper.TimedPrices.Bounds

/-! Separation of the failed threshold gives positive total floor weight.
The old plan pays for the reduced costs and for the stock at price jumps. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Matrix VASS.Linear VASS.Linear.Timeline

variable {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {P : Job n I J} {v : K → VASS.Linear.Timeline.Step n I J} {x : K → ℝ}
    {R : Finset I} {S : Finset (Fin (n+1))} {b : ℝ}

theorem extended_slack (he : P.stock v x n = P.request) (hS : ∀ h ∈ S, h.val < n)
    (y : FloorRow n I J S → ℝ) :
    y ⬝ᵥ (floorColumns v R S *ᵥ x - floorTargets P R S b) =
      combinedWeight R y ⬝ᵥ (entries v *ᵥ x - rhs P) - (∑ h : S, floorWeight y h) * b := by
  have hr (h : S) : (floorColumns v R S *ᵥ x - floorTargets P R S b) (.inr h) =
      (∑ i ∈ R, (entries v *ᵥ x - rhs P) (.inl (h.val,i))) - b := by
    rw [floor_row,cutMass]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [stock_slack,Job.need,if_neg (ne_of_lt (hS h h.2)),Pi.zero_apply,sub_zero]
  have ordinary (c : Constraint n I J) :
      (floorColumns v R S *ᵥ x - floorTargets P R S b) (.inl (.inl c)) =
        (entries v *ᵥ x - rhs P) c := rfl
  have hx (i : I) : (floorColumns v R S *ᵥ x - floorTargets P R S b) (.inl (.inr i)) = 0 := by
    rw [exit_row,he,sub_self]
  rw [combined_pairing]
  simp only [dotProduct,Fintype.sum_sum_type,ordinary,hx,
    mul_zero,Finset.sum_const_zero,add_zero,hr,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,
    baseWeight,floorWeight] <;> ring

theorem one_separator (hp : Plan P v x) (he : P.stock v x n = P.request)
    (hS : ∀ h ∈ S, h.val < n) (hf : ¬ Holds P v R S b) :
    ∃ z m a B, 0 < B ∧ Prices P v x z m a (B*b) ∧ ∀ i ∈ R, B ≤ ∑ h ∈ S, m h i := by
  classical
  let A := floorColumns v R S
  let β := floorTargets P R S b
  have hn : ¬ ∃ t, Program.Feasible A β t := by
    rintro ⟨t,ht⟩
    exact hf ⟨t,(floor_feasible hp.legal).mp ht⟩
  have hsep := mt (Program.alternative A β).mpr hn
  push Not at hsep
  obtain ⟨y,hy,hpos⟩ := hsep
  let u := combinedWeight R y
  let z := endWeight y
  let m := cutPart u
  let a := feePart u
  let B := ∑ h : S, floorWeight y h
  have hu : 0 ≤ u := combined_nonneg R hy.1
  have hm : 0 ≤ m := fun h i => hu (.inl (h,i))
  have ha : 0 ≤ a := fun j => hu (.inr j)
  have hc (k) : 0 ≤ pairing z m a (v k) := by
    rw [← column_pairing]
    exact neg_nonneg.mpr (hy.2 k)
  have hcost : (0 - y ᵥ* A) ⬝ᵥ x = ∑ k, x k * pairing z m a (v k) := by
    simp only [dotProduct,Pi.sub_apply,Pi.zero_apply,zero_sub]
    apply Finset.sum_congr rfl
    intro k _
    change (-(y ᵥ* floorColumns v R S) k) * x k = x k * pairing z m a (v k)
    rw [column_pairing R y k,mul_comm]
  have hg := Program.gap A β 0 x y
  rw [hcost,extended_slack he hS,primal_slacks,zero_dotProduct,zero_sub] at hg
  have hnonneg : 0 ≤ a ⬝ᵥ (P.budget - usage v x) :=
    dotProduct_nonneg_of_nonneg ha (fun j => sub_nonneg.mpr (hp.fees j))
  have hcharge : (∑ k, x k * pairing z m a (v k)) + stockGap P v x m < B*b := by
    change (∑ k, x k * pairing z m a (v k)) +
      (stockGap P v x m + a ⬝ᵥ (P.budget - usage v x) - B*b) = - (y ⬝ᵥ β) at hg
    linarith only [hg,hpos,hnonneg]
  have hB : 0 ≤ B := Finset.sum_nonneg fun h _ => hy.1 (.inr h)
  refine ⟨z,m,a,B,lt_of_le_of_ne hB ?_,⟨hm,ha,hc,hcharge.le⟩,fun i hi => combined_cuts R hy.1 hi⟩
  intro hzero
  rw [← hzero,zero_mul] at hcharge
  exact hcharge.not_ge (add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hp.nonneg k) (hc k))
    (stock_gap_nonneg hp hm))

end VASS.Ordinary.Raw.Terminal.Redemption.FL
