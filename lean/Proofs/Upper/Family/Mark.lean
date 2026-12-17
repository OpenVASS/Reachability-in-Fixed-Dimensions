import Statements.Family
import Proofs.Upper.Dual.Bound

namespace VASS.Linear.Ordered.Family
open Visits

variable {I X J T : Type} {U : I → Type} {d M : ℕ} {s c : I → ℕ}
    {F : Family I X J T U d s c} {w : X → ℝ} {i : I} {S : Finset I}
    [Fintype X] {R : ℝ} {E : I → ℝ}
    {n : (i : I) → Fin (s i) → Fin (c i) → ℝ}
    {z : (i : I) → Fin (s i+1) → Stock d}

variable [Fintype J] [Fintype T]

theorem exterior_mark (hv : F.Valid M) (h : F.Design w n z R E) :
    (∃ t, evaluate (F.mark t) w ≤ exteriorBound
      (Fintype.card X) (Fintype.card J) (Fintype.card T) M R) ∨
    ∃ x, Strict F.L F.mark x ∧ Bounded (box (Fintype.card X + Fintype.card T + 1)
      (Fintype.card J + Fintype.card T) M) x := by
  rcases strict_alternative F.L F.mark M hv.positive hv.equations hv.marks with
      hs | ⟨μ,α,β,hc,hμ,_,_⟩
  · exact .inr hs
  obtain ⟨t,ht⟩ := hc.1
  refine .inl ⟨t,?_⟩
  have ha : 0 ≤ ∑ x, (α x : ℝ)*w x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h.inputs _)
  have hb : evaluate (F.mark t) w ≤ (β t : ℝ)*evaluate (F.mark t) w :=
    le_mul_of_one_le_left (h.marks t) (by exact_mod_cast (show 1 ≤ β t from ht))
  have hsum := abs_price_sum hμ h.equations
  apply le_trans _ ((le_abs_self _).trans hsum)
  rw [dual_identity F.L F.mark μ α β hc w]
  apply le_add_of_nonneg_of_le ha
  exact hb.trans (Finset.single_le_sum (f := fun t => (β t : ℝ)*evaluate (F.mark t) w)
    (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h.marks _)) (Finset.mem_univ t))

end VASS.Linear.Ordered.Family
