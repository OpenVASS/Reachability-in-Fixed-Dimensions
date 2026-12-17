import Statements.Cut
import Proofs.Upper.Dual.Identity
import Mathlib.Tactic.Linarith

namespace VASS.Linear

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    {L : J → I → ℤ} {O : T → I → ℤ} {μ : J → ℤ} {α : I → ℕ} {β : T → ℕ}
    {B : ℕ} {R : ℝ} {w x : I → ℝ}

theorem evaluate_sub (a : I → ℤ) (w x : I → ℝ) :
    evaluate a (w-x) = evaluate a w - evaluate a x := by
  simp only [evaluate,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem evaluate_add (a : I → ℤ) (w x : I → ℝ) :
    evaluate a (w+x) = evaluate a w + evaluate a x := by
  simp only [evaluate,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem evaluate_zero (a : I → ℤ) : evaluate a 0 = 0 := by simp [evaluate]

theorem abs_price_sum (h : ∀ j, (μ j).natAbs ≤ B) {p : J → ℝ} (hp : ∀ j, |p j| ≤ R) :
    |∑ j, (μ j : ℝ) * p j| ≤ (Fintype.card J * B : ℕ) * R := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j : J, (B : ℝ)*R := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have he : |(μ i : ℝ)| ≤ (B : ℝ) := by
        have ht : |μ i| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs];exact_mod_cast h i
        exact_mod_cast ht
      exact mul_le_mul he (hp i) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem Certificate.low (hc : Certificate L O μ α β)
    (hb : Bounded B β) (hr : 0 ≤ R) (hx : ∀ i, 0 ≤ x i)
    (he : ∀ t, -R ≤ evaluate (O t) x) :
    -((Fintype.card T*B : ℕ) * R) ≤ ∑ j, (μ j : ℝ)*evaluate (L j) x := by
  rw [dual_identity L O μ α β hc x]
  have ha : 0 ≤ ∑ i, (α i : ℝ)*x i :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hx _)
  apply le_add_of_nonneg_of_le ha
  calc
    _ = ∑ _t : T, (B : ℝ)*(-R) := by simp [nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t _
      have hh : (β t : ℝ) ≤ B := by exact_mod_cast hb t
      exact (mul_le_mul_of_nonpos_right hh (neg_nonpos.mpr hr)).trans
        (mul_le_mul_of_nonneg_left (he t) (Nat.cast_nonneg _))

omit [Fintype T] in
theorem Cut.complement (h : Cut O w x) : Cut O w (w-x) := by
  constructor
  · intro i;rw [Pi.sub_apply];have := h.1 i;constructor <;> linarith
  · intro t
    rw [evaluate_sub]
    rcases h.2 t with he | he
    · right;rw [he,sub_zero]
    · left;rw [he,sub_self]

omit [Fintype T] in
theorem Cut.lower (h : Cut O w x) (hr : 0 ≤ R) (hw : ∀ t, -R ≤ evaluate (O t) w) (t : T) :
    -R ≤ evaluate (O t) x := by
  rcases h.2 t with e | e
  · rw [e];exact neg_nonpos.mpr hr
  · rw [e];exact hw t

end VASS.Linear
