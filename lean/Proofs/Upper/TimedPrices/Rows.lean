import Statements.TimedPrices
import Proofs.Upper.RealDual.Theorem

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}

abbrev Constraint (n : ℕ) (I J : Type) := (Fin (n+1) × I) ⊕ J

def entries (v : K → Step n I J) : Matrix (Constraint n I J) K ℝ :=
  Matrix.of (Sum.elim (fun hi k =>
    if (v k).time.val < hi.1.val then (v k).change hi.2 else 0)
    (fun j k => -(v k).pay j))

def rhs (P : Job n I J) : Constraint n I J → ℝ :=
  Sum.elim (fun hi => P.need hi.1.val hi.2 - P.start hi.2) (-P.budget)

def lengths (v : K → Step n I J) (k : K) := (v k).cost

theorem full_cost (v : K → Step n I J) (x : K → ℝ) :
    lengths v ⬝ᵥ x = cost v x n := by
  simp [cost,lengths,dotProduct,mul_comm]

theorem stock_slack (P : Job n I J) (v : K → Step n I J) (x : K → ℝ) (h : Fin (n+1)) (i : I) :
    (entries v *ᵥ x - rhs P) (.inl (h,i)) = P.stock v x h i - P.need h i := by
  simp [entries,mulVec,dotProduct,rhs,Job.stock,mul_comm]
  linarith

theorem fee_slack (P : Job n I J) (v : K → Step n I J) (x : K → ℝ) (j : J) :
    (entries v *ᵥ x - rhs P) (.inr j) = P.budget j - usage v x j := by
  simp [entries,mulVec,dotProduct,rhs,usage,Finset.sum_neg_distrib,mul_comm]
  linarith

theorem feasible_iff (hl : ∀ k, P.legal (v k)) :
    Program.Feasible (entries v) (rhs P) x ↔ Plan P v x := by
  constructor
  · rintro ⟨hx,hr⟩
    have h : 0 ≤ entries v *ᵥ x - rhs P := fun s => sub_nonneg.mpr (hr s)
    refine ⟨hl,hx,fun t ht i => sub_nonneg.mp ?_,fun j => sub_nonneg.mp ?_⟩
    · exact (stock_slack P v x ⟨t,Nat.lt_succ_of_le ht⟩ i) ▸ h _
    rw [← fee_slack]
    exact h _
  intro hp
  refine ⟨hp.nonneg,fun i => sub_nonneg.mp (show 0 ≤ (entries v *ᵥ x - rhs P) i from ?_)⟩
  rcases i with ⟨t,i⟩|j
  · rw [stock_slack]
    exact sub_nonneg.mpr (hp.paid _ (Nat.le_of_lt_succ t.isLt) i)
  rw [fee_slack]
  exact sub_nonneg.mpr (hp.fees j)

end VASS.Linear.Timeline
