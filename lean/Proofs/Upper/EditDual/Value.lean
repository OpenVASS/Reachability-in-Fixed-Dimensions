import Proofs.Upper.EditDual.Rows

/-! Two ways of evaluating a linear combination of the rows. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}
    {c : ℝ} {L M : ℕ}
    {F B C : ℕ → I → ℝ} {Z : J → ℝ}
    {A : Row I J h → ℝ} {W : Peak I h → ℝ}

def coord (h : ℕ) (F : ℕ → I → ℝ) (Z : J → ℝ) : Row I J h → ℝ
  | .inl (i,t) => F t i
  | .inr j => Z j

def allowance (h : ℕ) (B C : ℕ → I → ℝ) : Peak I h → ℝ
  | .inl (i,t) => B t i
  | .inr (i,t) => C t i

theorem locate (f : ℕ → ℝ) (x : ℝ) (ht : t < h) :
    ∑ u : Fin h, f u * (if t = u.val then x else 0) = f t * x := by
  rw [Fin.sum_univ_eq_sum_range (fun u => f u * (if t = u then x else 0))]
  simp [mul_ite,ht]

variable [Fintype I] [Fintype J]

noncomputable def offer (F B C : ℕ → I → ℝ) (Z : J → ℝ) (e : Item I J) :=
  (F e.time + B e.time) ⬝ᵥ e.input - (F (e.time+1) - C e.time) ⬝ᵥ e.output - Z ⬝ᵥ e.obs

theorem signed_eval (ht : (v u).time < h) (F : ℕ → I → ℝ) (Z : J → ℝ) :
    (∑ i, coord h F Z i * signed h v i u) =
      F (v u).time ⬝ᵥ (v u).input - F ((v u).time+1) ⬝ᵥ (v u).output - Z ⬝ᵥ (v u).obs := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,coord,signed,mul_neg,
    mul_sub,sum_neg_distrib,sum_sub_distrib,dotProduct,← sub_eq_add_neg]
  congr 2 <;> refine sum_congr rfl ?_
  · exact fun i _ => locate (fun t => F t i) _ (by omega)
  · exact fun i _ => locate (fun t => F t i) _ (by omega)

omit [Fintype J] in
theorem peak_eval (ht : (v u).time < h) (B C : ℕ → I → ℝ) :
    (∑ i, allowance h B C i * peaks h v i u) =
      B (v u).time ⬝ᵥ (v u).input + C (v u).time ⬝ᵥ (v u).output := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,allowance,peaks,dotProduct]
  congr 1 <;> refine sum_congr rfl ?_
  · exact fun i _ => locate (fun t => B t i) _ ht
  · exact fun i _ => locate (fun t => C t i) _ ht

theorem offer_eq (ht : (v u).time < h) (F B C : ℕ → I → ℝ) (Z : J → ℝ) :
    offer F B C Z (v u) =
      (∑ i, coord h F Z i * signed h v i u) + ∑ j, allowance h B C j * peaks h v j u := by
  rw [signed_eval ht,peak_eval ht,offer,add_dotProduct,sub_dotProduct]
  ring

theorem combine {R : Type} [Fintype R] [Fintype U] (f : R → ℝ) (M : R → U → ℝ)
    (m : U → ℝ) : (∑ u, m u * ∑ i, f i * M i u) = ∑ i, f i * (M i ⬝ᵥ m) := by
  simp only [dotProduct,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by ring

theorem total [Fintype U] (ht : ∀ u, (v u).time < h) (F B C : ℕ → I → ℝ) (Z : J → ℝ)
    (m : U → ℝ) : (∑ u, m u * offer F B C Z (v u)) =
      (∑ i, coord h F Z i * (signed h v i ⬝ᵥ m)) +
      ∑ j, allowance h B C j * (peaks h v j ⬝ᵥ m) := by
  simp_rw [offer_eq (ht _) F B C Z,mul_add,sum_add_distrib,combine]

end VASS.Linear.Edit
