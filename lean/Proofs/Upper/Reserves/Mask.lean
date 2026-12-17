import Statements.Partition
import Proofs.Upper.Dual.Bound

namespace VASS.Linear.Ordered.Family

variable {X : Type} [Fintype X] {p : X → Bool} {a : X → ℤ}

def keep (p : X → Bool) (w : X → ℝ) (x : X) := if p x then w x else 0

theorem OnSide.left (h : OnSide p true a) (w : X → ℝ) :
    evaluate a (keep p w) = evaluate a w := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases he : p x = true
  · simp [keep,he]
  · simp [h x he]

theorem OnSide.right (h : OnSide p false a) (w : X → ℝ) :
    evaluate a (keep p w) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases he : p x = true
  · simp [h x (by simp [he])]
  · simp [keep,he]

theorem mask_cut {T : Type} {O : T → X → ℤ} {w : X → ℝ}
    (h : ∀ t, Local p (O t)) (hw : ∀ x, 0 ≤ w x) : Cut O w (keep p w) := by
  constructor
  · intro x;unfold keep;split <;> simp [hw]
  · intro t
    rcases h t with hl | hr
    · exact .inr (hl.left w)
    · exact .inl (hr.right w)

theorem cross {d : ℕ} (A : Fin d → ℤ) (L : Fin d → X → ℤ) (w : X → ℝ)
    (hl : ∀ k, OnSide p true (L k))
    (he : ∀ x, p x = true → a x = ∑ k, A k * L k x) :
    evaluate a (keep p w) = evaluate A (Visits.project L w) := by
  unfold evaluate Visits.project
  rw [sum_evaluate A L]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p x = true
  · simp [keep,hx,he x hx]
  · simp [keep,hx,fun k => hl k x hx]

end VASS.Linear.Ordered.Family
