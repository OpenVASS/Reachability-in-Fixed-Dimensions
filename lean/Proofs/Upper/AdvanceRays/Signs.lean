import Proofs.Upper.AdvanceRays.Matrix

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {M : ℕ} {J H : Type}

namespace Ray

variable [Fintype J] {A A' : Form d J} {L : List (Form d J)} {w₀ w' z₀ : J → ℝ}

theorem weak_add {P : H → J → ℤ} (h : Weak P w₀) (g : Weak P w') : Weak P (w₀+w') := by
  refine ⟨fun _ => add_nonneg (h.1 _) (g.1 _),fun j => ?_⟩
  rw [evaluate_add]
  exact add_nonneg (h.2 j) (g.2 j)

theorem weak_scale {P : H → J → ℤ} (h : Weak P w₀) (ha : 0 ≤ α) : Weak P (α • w₀) := by
  refine ⟨fun _ => mul_nonneg ha (h.1 _),fun j => ?_⟩
  rw [evaluate_smul]
  exact mul_nonneg ha (h.2 j)

theorem weak_sign (h : Weak (matrix T A L w₀) w') (he : A' ∈ L) (i : Fin d) :
    0 ≤ evaluate (signed (A' i) w₀) w' := by
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp he
  exact h.2 (.inr (k,i))

theorem abs_signed {a : J → ℤ} (h : 0 ≤ evaluate (signed a w₀) w') :
    |evaluate a w'| = evaluate (signed a w₀) w' := by
  rw [signed_eval] at h ⊢
  split <;> simp_all only [if_pos,if_neg,not_false_eq_true] <;>
    first | exact abs_of_nonneg h | exact abs_of_nonpos (neg_nonneg.mp h)

theorem variation_add (h : Weak (matrix T A L w₀) w')
    (g : Weak (matrix T A L w₀) z₀) (he : A' ∈ L) :
    variation (value A' (w'+z₀)) = variation (value A' w') + variation (value A' z₀) := by
  ext i
  simp only [variation,value,Pi.add_apply]
  rw [abs_signed (weak_sign (weak_add h g) he i),abs_signed (weak_sign h he i),
    abs_signed (weak_sign g he i),evaluate_add]

theorem word_add (L : List (Form d J)) (x y : J → ℝ) :
    Together (word L x) (word L y) (word L (x+y)) := by
  induction L with
  | nil => exact .nil
  | cons F L ih =>
    change Together (_::_) (_::_) (value F (x+y) :: word L (x+y))
    rw [value_add]
    exact .cons ih

theorem expense_add (h : Weak (matrix T A L w₀) w') (g : Weak (matrix T A L w₀) z₀) :
    expense (word L (w'+z₀)) = expense (word L w') + expense (word L z₀) := by
  suffices ∀ U : List (Form d J), U ⊆ L →
      expense (word U (w'+z₀)) = expense (word U w') + expense (word U z₀) from
    this _ (List.Subset.refl _)
  intro U hs
  induction U with
  | nil => simp [word]
  | cons F U ih =>
    obtain ⟨he,ht⟩ := List.cons_subset.mp hs
    simp only [word,List.map_cons,expense_cons] at ih ⊢
    rw [variation_add h g he,ih ht,add_add_add_comm]

end Ray
end VASS.Linear.Ledger
