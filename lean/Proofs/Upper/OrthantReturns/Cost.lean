import Statements.OrthantReturns
import Proofs.Upper.VisitBudget.Pay

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {γ : Row d} {N U : Type} [Fintype N] [Fintype U] {f : N → Stock d}
    {s : N → ℝ} {w₀ : N → List (Arc d)}

theorem SameSigns.refl (z : Stock d) : SameSigns z z :=
  fun _ => ⟨id,id⟩

theorem sameSigns_sum (hf : ∀ i, SameSigns z (f i)) (hs : 0 ≤ s) :
    SameSigns z (∑ j, s j • f j) := by
  intro i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  exact ⟨fun h => Finset.sum_nonneg fun j _ => mul_nonneg (hs j) (((hf j) i).1 h),
    fun h => Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hs j) (((hf j) i).2 h)⟩

theorem SameSigns.variation_eq (hx : SameSigns z x) (hf : ∀ i, SameSigns z (f i))
    (he : ∑ j, s j • f j = x) : ∑ j, s j • variation (f j) = variation x := by
  ext i
  have hi := congrFun he i
  simp only [variation,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
  rcases le_total 0 (z i) with h|h
  · simpa only [abs_of_nonneg ((hx i).1 h),fun j => abs_of_nonneg ((hf j i).1 h)] using hi
  simp only [abs_of_nonpos ((hx i).2 h),fun j => abs_of_nonpos ((hf j i).2 h),
    mul_neg,Finset.sum_neg_distrib,hi]

theorem SameSigns.spent_eq (hx : SameSigns z x) (hf : ∀ i, SameSigns z (f i))
    (he : ∑ j, s j • f j = x) (I : Letter d P) :
    ∑ j, s j • spent I [f j] = spent I [x] := by
  have hv := hx.variation_eq hf he
  funext j
  rcases j with a|i|i
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,spent,Sum.elim_inl,List.sum_singleton,
      evaluate,← he,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  · have hi := congrFun he i
    have hv' := congrFun hv i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,spent,Sum.elim_inr,Sum.elim_inl,
      List.sum_singleton,expense_cons,expense_nil,add_zero,mul_add,Finset.sum_add_distrib] at hi hv' ⊢
    rw [hi,hv']
  have hi := congrFun he i
  have hv' := congrFun hv i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,spent,Sum.elim_inr,
    List.sum_singleton,expense_cons,expense_nil,add_zero,mul_sub,Finset.sum_sub_distrib] at hi hv' ⊢
  rw [hi,hv']

end Retain
end VASS.Ordinary.Raw.Terminal
