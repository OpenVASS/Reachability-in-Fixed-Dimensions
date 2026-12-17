import Statements.ActualLedger
import Statements.AdvanceSupport
import Proofs.Upper.FailedSelection.Groups

/-! Grouping consecutive returns preserves the stock obligations. Every positive
coordinate of a grouped partial sum is at least one. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {l : Stock d}

variable {u l : List (Stock d)}

theorem ActualLedger.integer (ha : ActualLedger G H C E m) (hu : u ⊆ m) :
    ∃ z : Row d, liftRow z = u.sum := by
  induction u with
  | nil =>
    refine ⟨0,?_⟩
    ext i
    simp [liftRow]
  | cons x u ih =>
    obtain ⟨hx,hu'⟩ := List.cons_subset.mp hu
    obtain ⟨z,hz⟩ := ha.integral x hx
    obtain ⟨w,hw⟩ := ih hu'
    refine ⟨z+w,?_⟩
    rw [List.sum_cons,← hz,← hw]
    ext i
    simp [liftRow]

theorem ActualLedger.grouped (ha : ActualLedger G H C E m) (hv : Coarsens m l)
    (T : Finset (Fin d)) : Ledger.Paid T (opening C E) l ∧ Ledger.Separated T l := by
  constructor
  · intro u hu i hi
    obtain ⟨a,has,h⟩ := hv.cut hu
    rw [h]
    exact ha.paid T a has i hi
  · intro u hu i _ hpos
    obtain ⟨a,has,h⟩ := hv.cut hu
    obtain ⟨z,hz⟩ := ha.integer has.subset
    rw [h,← hz] at hpos ⊢
    have h' : 0 < z i := by exact_mod_cast (show 0 < (z i : ℝ) from hpos)
    change (1 : ℝ) ≤ (z i : ℝ)
    exact_mod_cast (show (1 : ℤ) ≤ z i by omega)

end VASS.Ordinary.Raw.Terminal.Outer
