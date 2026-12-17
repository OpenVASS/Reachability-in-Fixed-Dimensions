import Statements.SplitResidual
import Proofs.Upper.AdvanceRays.Theorem

/-! Equality of the physical expense and the nonpositive old signs
force every change in the zero-total part to vanish on D. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Residual


theorem no_credit (h : ∀ v ∈ p, v i ≤ 0) :
    expense p i = -p.sum i := by
  induction p with
  | nil => simp
  | cons v p ih =>
    rw [List.sum_cons,expense_cons,Pi.add_apply,Pi.add_apply,
      ih (fun _ hv => h _ (List.mem_cons_of_mem _ hv))]
    change |v i| + _ = _
    rw [abs_of_nonpos (h _ List.mem_cons_self)]
    ring

theorem silent (h : expense p i = 0) : ∀ v ∈ p, v i = 0 := by
  induction p with
  | nil => simp
  | cons v p ih =>
    rw [expense_cons,Pi.add_apply] at h
    have hv : 0 ≤ variation v i := abs_nonneg _
    have hp : 0 ≤ expense p i := expense_nonneg p i
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact abs_eq_zero.mp (show variation w i = 0 by linarith only [h,hp,hv])
    exact ih (by linarith only [h,hp,hv]) w hw

theorem no_change (ht : Together q r p) (he : expense p = expense q + expense r)
    (hi : ∀ v ∈ p, ∀ i ∈ D, v i ≤ 0) (hz : ∀ i ∈ D, r.sum i = 0) :
    ∀ v ∈ r, ∀ i ∈ D, v i = 0 := by
  intro v hv i hD
  have hp := no_credit (p := p) (i := i) (fun v h => hi _ h i hD)
  rw [he,ht.total,Pi.add_apply,Pi.add_apply,hz i hD,add_zero] at hp
  have hq := (neg_le_abs (q.sum i)).trans (abs_sum q i)
  have hr : 0 ≤ expense r i := expense_nonneg r i
  exact silent (by linarith only [hp,hq,hr] : expense r i = 0) v hv

theorem fixed (ht : Together q r p) (hz : ∀ v ∈ r, ∀ i ∈ D, v i = 0) :
    List.Forall₂ (fun (v w : Stock d) => ∀ i ∈ D, v i = w i) p q := by
  induction ht with
  | nil => exact .nil
  | cons _ ih =>
    refine .cons ?_ (ih (fun _ hv => hz _ (List.mem_cons_of_mem _ hv)))
    intro i hi
    rw [Pi.add_apply,hz _ List.mem_cons_self i hi,add_zero]

theorem signs (ht : List.Forall₂ (fun (v w : Stock d) => ∀ i ∈ D, v i = w i) p q)
    (hi : ∀ v ∈ p, ∀ i ∈ D, v i ≤ 0) : ∀ v ∈ q, ∀ i ∈ D, v i ≤ 0 := by
  induction ht with
  | nil => simp
  | cons h _ ih =>
    intro v hv i hD
    rcases List.mem_cons.mp hv with rfl|hv
    · rw [← h i hD]
      exact hi _ List.mem_cons_self i hD
    exact ih (fun _ hv => hi _ (List.mem_cons_of_mem _ hv)) _ hv i hD

end Residual
end VASS.Linear.Ledger
