import Statements.EditDual
import Proofs.Upper.RealDual.Theorem
import Mathlib.Data.Fintype.Sum

/-! A length inequality with absolute values and a single maximum gives
signed prices in a box and nonnegative prices in a simplex. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}
    {c : ℝ} {L M : ℕ}

namespace Boxes

variable {V W : Type} {R : V → U → ℝ} {H : W → U → ℝ} {f : U → ℝ}
    {x : U ⊕ V ⊕ Unit → ℝ} {y : V ⊕ V ⊕ W → ℝ} [Fintype V] [Fintype U]

noncomputable def entries (R : V → U → ℝ) (H : W → U → ℝ) :
    Matrix (V ⊕ V ⊕ W) (U ⊕ V ⊕ Unit) ℝ := by
  classical
  exact Matrix.of (Sum.elim
    (fun i => Sum.elim (-R i) (Sum.elim (Pi.single i 1) 0))
    (Sum.elim (fun i => Sum.elim (R i) (Sum.elim (Pi.single i 1) 0))
      (fun j => Sum.elim (-H j) (Sum.elim 0 (fun _ => 1)))))

def price (K : ℕ) (f : U → ℝ) : U ⊕ V ⊕ Unit → ℝ :=
  Sum.elim (-f) (fun _ => K)

theorem abs_le_amount (hx : Program.Feasible (entries R H) 0 x) (i : V) :
    |R i ⬝ᵥ (fun u => x (.inl u))| ≤ x (.inr (.inl i)) := by
  have h₁ := hx.2 (.inl i)
  have h₂ := hx.2 (.inr (.inl i))
  simp [entries,mulVec,dotProduct,Fintype.sum_sum_type,Pi.single_apply,ite_mul,
    sum_neg_distrib] at h₁ h₂
  rw [abs_le,dotProduct]
  constructor <;> linarith

theorem cap (hx : Program.Feasible (entries R H) 0 x) (j : W) :
    H j ⬝ᵥ (fun u => x (.inl u)) ≤ x (.inr (.inr ())) := by
  have h₁ := hx.2 (.inr (.inr j))
  simp [entries,mulVec,dotProduct,Fintype.sum_sum_type,sum_neg_distrib] at h₁
  rw [dotProduct]
  linarith

theorem control
    (h : ∀ m, 0 ≤ m → ∀ c : ℝ, 0 ≤ c → (∀ j, H j ⬝ᵥ m ≤ c) →
      f ⬝ᵥ m ≤ K * ((∑ i, |R i ⬝ᵥ m|) + c))
    (hx : Program.Feasible (entries R H) 0 x) : 0 ≤ price K f ⬝ᵥ x := by
  have he := h (fun u => x (.inl u)) (fun u => hx.1 _) (x (.inr (.inr ()))) (hx.1 _) (cap hx)
  have hh := he.trans (mul_le_mul_of_nonneg_left (add_le_add
    (sum_le_sum (fun i _ => abs_le_amount hx i)) le_rfl) (Nat.cast_nonneg _))
  simp only [price,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
    neg_mul,sum_neg_distrib,Fintype.sum_unique,← mul_sum]
  rw [dotProduct,mul_add] at hh
  linarith only [hh]

theorem prices [Fintype W]
    (h : ∀ m, 0 ≤ m → ∀ c : ℝ, 0 ≤ c → (∀ j, H j ⬝ᵥ m ≤ c) →
      f ⬝ᵥ m ≤ K * ((∑ i, |R i ⬝ᵥ m|) + c)) :
    ∃ (q : V → ℝ) (b : W → ℝ), (∀ i, |q i| ≤ K) ∧ 0 ≤ b ∧ (∑ j, b j) ≤ K ∧
      ∀ u, f u ≤ (∑ i, q i * R i u) + ∑ j, b j * H j u := by
  have hx : Program.Feasible (entries R H) 0 0 := ⟨le_rfl,by simp⟩
  obtain ⟨y,hy,_⟩ := Program.prices hx (fun _ hx => control h hx)
  refine ⟨fun i => y (.inl i) - y (.inr (.inl i)),fun j => y (.inr (.inr j)),?_,
    fun j => hy.1 _,?_,?_⟩
  · intro i
    have he := hy.2 (.inr (.inl i))
    simp [price,entries,vecMul,dotProduct,Fintype.sum_sum_type,Pi.single_apply,mul_ite] at he
    have h₁ : 0 ≤ y (.inl i) := hy.1 _
    have h₂ : 0 ≤ y (.inr (.inl i)) := hy.1 _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have he := hy.2 (.inr (.inr ()))
    simpa [price,entries,vecMul,dotProduct,Fintype.sum_sum_type] using he
  · intro u
    have he := hy.2 (.inl u)
    simp [price,entries,vecMul,dotProduct,Fintype.sum_sum_type,sum_neg_distrib] at he
    simp_rw [sub_mul,sum_sub_distrib]
    linarith only [he]

end Boxes

end VASS.Linear.Edit
