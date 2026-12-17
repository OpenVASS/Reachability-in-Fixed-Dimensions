import Statements.Family
import Proofs.Upper.Visits.Values

/-! Extending rows to a common list of variables. Only the exterior
variables are shared. A central row sees its own private block. -/

namespace VASS.Linear.Ordered.Family
open Visits

variable {X I : Type} {Y : I → Type} {M : ℕ}

abbrev Combined (X : Type) (Y : I → Type) := X ⊕ Sigma Y

def joint {A : Type} (x : X → A) (y : (i : I) → Y i → A) : Combined X Y → A :=
  Sum.elim x (fun p => y p.1 p.2)

def common (Y : I → Type) (a : X → ℤ) : Combined X Y → ℤ := Sum.elim a 0

variable [DecidableEq I]

def localRow (i : I) (a : X ⊕ Y i → ℤ) : Combined X Y → ℤ :=
  Sum.elim (fun x => a (.inl x))
    (fun p => (Function.update (β := fun j => Y j → ℤ) 0 i
      (fun q => a (.inr q)) p.1) p.2)

omit [DecidableEq I] in
theorem fits_common {a : X → ℤ} (h : ∀ x, (a x).natAbs ≤ M) :
    ∀ x, (common Y a x).natAbs ≤ M := by
  rintro (x | x)
  · exact h x
  · exact Nat.zero_le _

theorem fits_local {i : I} {a : X ⊕ Y i → ℤ} (h : ∀ x, (a x).natAbs ≤ M) :
    ∀ x, (localRow i a x).natAbs ≤ M := by
  rintro (x | ⟨j,y⟩)
  · exact h _
  · by_cases he : j = i
    · subst j
      simp only [localRow,Sum.elim_inr,Function.update_self]
      exact h _
    · simp [localRow,Function.update_of_ne he]

variable [Fintype X] [Fintype I] [∀ i, Fintype (Y i)]

omit [DecidableEq I] in
theorem eval_common (a : X → ℤ) (x : X → ℝ) (y : (i : I) → Y i → ℝ) :
    evaluate (common Y a) (joint x y) = evaluate a x := by
  simp [common,joint,eval_sum,eval_empty]

theorem eval_local (i : I) (a : X ⊕ Y i → ℤ) (x : X → ℝ) (y : (i : I) → Y i → ℝ) :
    evaluate (localRow i a) (joint x y) = evaluate a (Sum.elim x (y i)) := by
  simp only [evaluate,localRow,joint,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_sigma]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

end VASS.Linear.Ordered.Family
