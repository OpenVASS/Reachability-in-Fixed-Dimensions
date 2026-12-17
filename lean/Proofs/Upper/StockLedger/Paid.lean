import Proofs.Upper.StockLedger.Expense

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}

theorem FreeOrder.paid (h : FreeOrder T x p) : Paid T x p := by
  intro u hu i hi
  linarith only [debit hu i,h i hi]

theorem FreeOrder.replace (h : FreeOrder T x p) (g : Preserves p q) :
    FreeOrder T x q := by
  intro i hi
  rw [g.1]
  exact (sub_le_sub (g.2 i) le_rfl).trans (h _ hi)

theorem FreeOrder.reserve (h : ∀ i ∈ T, expense p i + p.sum i ≤ 2*b i) :
    FreeOrder T (b-p.sum) p := by
  intro i hi
  simp only [Pi.sub_apply]
  linarith only [h i hi]

namespace Paid

theorem start (h : Paid T x p) (hi : i ∈ T) : 0 ≤ x i := by
  simpa using h _ List.nil_prefix i hi

theorem finish (h : Paid T x p) (hi : i ∈ T) : 0 ≤ (x+p.sum) i :=
  h _ (List.prefix_refl _) i hi

theorem mono (h : Paid T x p) (he : ∀ i ∈ T, x i ≤ y i) : Paid T y p :=
  fun _ hu i hi => (h _ hu i hi).trans (add_le_add (he i hi) le_rfl)

theorem sub (h : Paid T x p) (hr : R ⊆ T) : Paid R x p :=
  fun _ hu _ hi => h _ hu _ (hr hi)

theorem join (h : Paid T x p) (g : Paid R x p) : Paid (T ∪ R) x p := by
  intro u hu i hi
  exact (Finset.mem_union.mp hi).elim (h u hu i) (g u hu i)

theorem append (h : Paid T x p) (g : Paid T (x+p.sum) q) : Paid T x (p++q) := by
  intro u hu i hi
  rcases List.prefix_or_prefix_of_prefix hu (List.prefix_append p q) with hp|⟨v,rfl⟩
  · exact h _ hp _ hi
  have hv := (List.prefix_append_right_inj p).mp hu
  rw [List.sum_append,Pi.add_apply,← add_assoc]
  exact g _ hv _ hi

theorem first (h : Paid T x (p++q)) : Paid T x p :=
  fun _ hu => h _ (List.prefix_append_of_prefix hu)

theorem last (h : Paid T x (p++q)) : Paid T (x+p.sum) q := by
  intro u hu i hi
  have hg := h _ ((List.prefix_append_right_inj p).mpr hu) i hi
  rwa [List.sum_append,Pi.add_apply,← add_assoc] at hg

theorem single (hx : ∀ i ∈ T, 0 ≤ x i) (hy : ∀ i ∈ T, 0 ≤ (x+v) i) :
    Paid T x [v] := by
  intro u hu i hi
  rcases List.prefix_cons_iff.mp hu with rfl|⟨t,rfl,ht⟩
  · simpa using hx i hi
  · obtain rfl := List.eq_nil_of_prefix_nil ht
    simpa using hy i hi

end Paid
end VASS.Linear.Ledger
