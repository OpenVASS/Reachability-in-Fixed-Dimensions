import Statements.AdvanceSupport
import Proofs.Upper.StockLedger.Theorem
import Proofs.Upper.CompleteSections.Theorem

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

@[simp] theorem sum_scaled (α : ℝ) (p : List (Stock d)) : (scaled α p).sum = α • p.sum := by
  induction p with
  | nil => simp [scaled]
  | cons v p ih => simp only [scaled,List.map_cons,List.sum_cons,smul_add] at ih ⊢; rw [ih]

theorem expense_scaled (h : 0 ≤ α) (p : List (Stock d)) :
    expense (scaled α p) = α • expense p := by
  have hs (v : Stock d) : variation (α • v) = α • variation v := by
    ext i
    simp [variation,abs_mul,abs_of_nonneg h]
  induction p with
  | nil => simp [scaled]
  | cons v p ih =>
    rw [show scaled α (v::p) = α • v :: scaled α p from rfl,expense_cons,hs,ih,
      expense_cons,smul_add]

theorem Paid.scale (h : Paid T x p) (ha : 0 ≤ α) :
    Paid T (α • x) (scaled α p) := by
  intro u hu i hi
  obtain ⟨w,hw,rfl⟩ := List.prefix_map_iff.mp hu
  rw [← scaled,sum_scaled,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_add]
  exact mul_nonneg ha (h w hw i hi)

theorem Assigned.scale (h : Assigned f C cs p) (ha : 0 ≤ α) :
    Assigned f C cs (scaled α p) := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (hv.scale ha) ih

theorem Assigned.append (h : Assigned f C cs p) (g : Assigned f C ds q) :
    Assigned f C (cs++ds) (p++q) := by
  induction h with
  | nil => exact g
  | cons hv _ ih => exact .cons hv ih

theorem Assigned.cut {v' : List (Stock d)} (h : Assigned f C cs (u++v')) :
    ∃ us vs, cs = us++vs ∧ Assigned f C us u ∧ Assigned f C vs v' :=
  ⟨_,_,(List.take_append_drop u.length cs).symm,List.forall₂_take_append _ _ _ h,
    List.forall₂_drop_append _ _ _ h⟩

@[simp] theorem expense_zero (cs : List X) :
    expense (cs.map fun _ => (0 : Stock d)) = 0 := by
  have hz : variation (0 : Stock d) = 0 := by ext;simp [variation]
  simp [expense,hz]

theorem Paid.zeros (cs : List X) (hx : ∀ i ∈ T, 0 ≤ x i) :
    Paid T x (cs.map fun _ => 0) := by
  intro u hu i hi
  obtain ⟨w,_,rfl⟩ := List.prefix_map_iff.mp hu
  simpa using hx i hi

end VASS.Linear.Ledger
