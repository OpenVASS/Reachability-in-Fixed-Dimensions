import Statements.StockLedger
import Proofs.Upper.Conic.Basic
import Mathlib.Tactic.Linarith

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}

@[simp] theorem expense_nil : expense ([] : List (Stock d)) = 0 := rfl

theorem expense_cons (x : Stock d) (p : List (Stock d)) :
    expense (x::p) = variation x + expense p := by
  simp [expense]

@[simp] theorem expense_append (p q : List (Stock d)) :
    expense (p++q) = expense p + expense q := by
  simp [expense]

theorem abs_sum (p : List (Stock d)) (i : Fin d) : |p.sum i| ≤ expense p i := by
  induction p with
  | nil => simp
  | cons x p ih =>
    rw [List.sum_cons,expense_cons]
    exact (abs_add_le (x i) (p.sum i)).trans (add_le_add le_rfl ih)

theorem expense_nonneg (p : List (Stock d)) : 0 ≤ expense p :=
  fun i => (abs_nonneg _).trans (abs_sum p i)

theorem credit (h : u <+: p) (i : Fin d) : 2*u.sum i ≤ expense p i + p.sum i := by
  obtain ⟨v,rfl⟩ := h
  simp only [expense_append,List.sum_append,Pi.add_apply]
  linarith only [(abs_le.mp (abs_sum u i)).2,(abs_le.mp (abs_sum v i)).1]

theorem debit (h : u <+: p) (i : Fin d) : -2*u.sum i ≤ expense p i - p.sum i := by
  obtain ⟨v,rfl⟩ := h
  simp only [expense_append,List.sum_append,Pi.add_apply]
  linarith only [(abs_le.mp (abs_sum u i)).1,(abs_le.mp (abs_sum v i)).2]

namespace Preserves

theorem refl (p : List (Stock d)) : Preserves p p := ⟨rfl,le_rfl⟩

theorem trans (h : Preserves p q) (g : Preserves q r) : Preserves p r :=
  ⟨g.1.trans h.1,g.2.trans h.2⟩

theorem append {v' : List (Stock d)} (h : Preserves p q) (g : Preserves u v') :
    Preserves (p++u) (q++v') := by
  refine ⟨by rw [List.sum_append,List.sum_append,h.1,g.1],?_⟩
  rw [expense_append,expense_append]
  exact fun i => add_le_add (h.2 i) (g.2 i)

theorem single (p : List (Stock d)) : Preserves p [p.sum] := by
  refine ⟨by simp,?_⟩
  rw [expense_cons,expense_nil,add_zero]
  exact abs_sum _

theorem cons (v : Stock d) (h : Preserves p q) : Preserves (v::p) (v::q) :=
  (refl [v]).append h

end Preserves
end VASS.Linear.Ledger
