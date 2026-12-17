import Statements.FLDual
import Proofs.Upper.TimedPrices.Dual

/-! Add the reverse exit inequalities and one stock floor at each cut of
the requested interval. Feasibility of the new rows is exactly `Holds`. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Matrix VASS.Linear VASS.Linear.Timeline

variable {n : ℕ} {I J K : Type} [Fintype K]
    {P : Job n I J} {v : K → VASS.Linear.Timeline.Step n I J} {x : K → ℝ}
    {R : Finset I} {S : Finset (Fin (n+1))} {b : ℝ}

abbrev FloorRow (n : ℕ) (I J : Type) (S : Finset (Fin (n+1))) :=
  (Constraint n I J ⊕ I) ⊕ ↥S

def floorColumns (v : K → VASS.Linear.Timeline.Step n I J) (R : Finset I) (S : Finset (Fin (n+1))) :
    Matrix (FloorRow n I J S) K ℝ :=
  Matrix.of (Sum.elim (Sum.elim (entries v) (fun i k => -(v k).change i))
    (fun h k => ∑ i ∈ R, entries v (.inl (h.val,i)) k))

def floorTargets (P : Job n I J) (R : Finset I) (S : Finset (Fin (n+1))) (b : ℝ) :
    FloorRow n I J S → ℝ :=
  Sum.elim (Sum.elim (rhs P) (fun i => P.start i - P.request i))
    (fun _ => b - ∑ i ∈ R, P.start i)

@[simp] theorem ordinary_row (c : Constraint n I J) :
    (floorColumns v R S *ᵥ x) (.inl (.inl c)) = (entries v *ᵥ x) c := rfl

theorem exit_row (i : I) :
    (floorColumns v R S *ᵥ x - floorTargets P R S b) (.inl (.inr i)) =
      P.request i - P.stock v x n i := by
  simp only [Pi.sub_apply,floorColumns,floorTargets,mulVec,dotProduct,Matrix.of_apply,
    Sum.elim_inl,Sum.elim_inr,neg_mul,Finset.sum_neg_distrib,Job.stock,if_pos (Fin.isLt _)]
  rw [show (∑ k, (v k).change i * x k) = ∑ k, x k * (v k).change i from
    Finset.sum_congr rfl fun k _ => mul_comm _ _]
  ring

theorem floor_row (h : S) :
    (floorColumns v R S *ᵥ x - floorTargets P R S b) (.inr h) = cutMass P v x R h - b := by
  simp only [Pi.sub_apply,floorColumns,floorTargets,mulVec,dotProduct,Matrix.of_apply,
    Sum.elim_inr,cutMass,Job.stock,Finset.sum_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have he : (∑ i ∈ R, ∑ k, entries v (.inl (h.val,i)) k * x k) =
      ∑ i ∈ R, ∑ k, if (v k).time.val < h.val.val then x k * (v k).change i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    simp only [entries,Matrix.of_apply,Sum.elim_inl,ite_mul,zero_mul]
    split <;> simp [mul_comm]
  rw [he]
  ring

theorem floor_feasible (hl : ∀ k, P.legal (v k)) :
    Program.Feasible (floorColumns v R S) (floorTargets P R S b) x ↔
      Plan P v x ∧ P.stock v x n = P.request ∧ ∀ h ∈ S, b ≤ cutMass P v x R h := by
  constructor
  · intro h
    have hp : Plan P v x := (feasible_iff hl).mp ⟨h.1,fun c => h.2 (.inl (.inl c))⟩
    have hslack (r : FloorRow n I J S) : 0 ≤ (floorColumns v R S *ᵥ x - floorTargets P R S b) r :=
      sub_nonneg.mpr (h.2 r)
    refine ⟨hp,funext fun i => le_antisymm ?_ ?_,fun h hh => ?_⟩
    · have h' := hslack (.inl (.inr i))
      rw [exit_row] at h'
      exact sub_nonneg.mp h'
    · simpa [Job.need] using hp.paid n le_rfl i
    · have h' := hslack (.inr ⟨h,hh⟩)
      rw [floor_row] at h'
      exact sub_nonneg.mp h'
  rintro ⟨hp,he,hf⟩
  refine ⟨hp.nonneg,?_⟩
  rintro ((c|i)|h)
  · exact ((feasible_iff hl).mpr hp).2 c
  · apply sub_nonneg.mp
    change 0 ≤ (floorColumns v R S *ᵥ x - floorTargets P R S b) (.inl (.inr i))
    rw [exit_row,he,sub_self]
  apply sub_nonneg.mp
  change 0 ≤ (floorColumns v R S *ᵥ x - floorTargets P R S b) (.inr h)
  rw [floor_row]
  exact sub_nonneg.mpr (hf h h.2)

end VASS.Ordinary.Raw.Terminal.Redemption.FL
