import Statements.Plateau
import Proofs.Upper.PartialAdvance.Theorem

/-! Allocate the positive entrance of the forward plan to every central
cut. Its late part can be moved to one full section and paid entirely
out of the reverse plan's stock at the end of the central word. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Shelf

variable {G : ℕ} {ms : List X}


theorem pay_small (hα : 0 ≤ α)
    (hh : ∀ i ∈ T, α * expense u i ≤ y i) : Paid T y (scaled α u) := by
  apply FreeOrder.paid
  intro i hi
  have hh' : expense (scaled α u) i ≤ y i := by
    rw [expense_scaled hα]
    exact hh i hi
  have hv := (neg_le_abs ((scaled α u).sum i)).trans (abs_sum (scaled α u) i)
  linarith only [hh',hv]

theorem mix_preserves (hp : Preserves p (r++u)) (hq : Preserves p (q++s))
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (he : α+β=1) :
    Preserves p (scaled α r ++ scaled β q ++ scaled α u ++ scaled β s) := by
  have hscale (r : List (Stock d)) {a : ℝ} (ha : 0 ≤ a) (h : Preserves p r) :
      Preserves (scaled a p) (scaled a r) :=
    ⟨by rw [sum_scaled,sum_scaled,h.1],by
      rw [expense_scaled ha,expense_scaled ha]; exact weighted_order ha h.2⟩
  apply (Preserves.weighted hα hβ he).trans
  apply ((hscale _ hα hp).append (hscale _ hβ hq)).trans
  simp only [scaled,List.map_append]
  constructor
  · simp only [List.sum_append]
    ac_rfl
  simp only [expense_append]
  exact le_of_eq (by ac_rfl)

theorem shift (h : Advance f C T x x cs ds p r t)
    (hq : Paid T x (q++s)) (hu : Preserves t u)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (he : α+β=1)
    (hb : ∀ i ∈ T, α * expense p i ≤ β * (x+q.sum) i) :
    Paid T x (scaled α r ++ scaled β q ++ scaled α u ++ scaled β s) ∧
      ∀ i ∈ T, ∀ w, w <+: scaled β q ++ scaled α u →
        α * (x+r.sum) i ≤ (x+(scaled α r).sum) i + w.sum i := by
  have hx : α • x + β • x = x := by rw [← add_smul,he,one_smul]
  have hp : Paid T x (scaled α r) :=
    (h.supply.scale hα).mono (fun i hi => mul_le_of_le_one_left (h.supply.start hi)
      (by linarith only [he,hβ]))
  have hu' : Paid T (β • x + (scaled β q).sum) (scaled α u) := by
    rw [sum_scaled,← smul_add]
    apply pay_small hα
    intro i hi
    apply le_trans _ (hb i hi)
    apply mul_le_mul_of_nonneg_left _ hα
    have ht := h.preserve.2 i
    rw [expense_append,Pi.add_apply] at ht
    exact (hu.2 i).trans ((le_add_of_nonneg_left (expense_nonneg r i)).trans ht)
  have hm := (hq.first.scale hβ).append hu'
  have hx' : x+(scaled α r).sum = α • (x+r.sum) + β • x := by
    rw [sum_scaled,smul_add,add_right_comm _ _ (β • x),hx]
  have hc : ∀ i ∈ T, ∀ w, w <+: scaled β q ++ scaled α u →
      α * (x+r.sum) i ≤ (x+(scaled α r).sum) i + w.sum i := by
    intro i hi w hw
    rw [hx',Pi.add_apply,Pi.add_apply,add_assoc]
    exact le_add_of_nonneg_right (hm _ hw i hi)
  refine ⟨?_,hc⟩
  have hm' : Paid T (x+(scaled α r).sum) (scaled β q ++ scaled α u) := by
    intro w hw i hi
    exact (mul_nonneg hα (h.supply.finish hi)).trans (hc i hi w hw)
  rw [List.append_assoc (scaled α r) (scaled β q)]
  apply (hp.append hm').append
  apply (hq.last.scale hβ).mono
  intro i hi
  have hfinal : x+(scaled α r ++ (scaled β q ++ scaled α u)).sum =
      α • (x+p.sum) + β • (x+q.sum) := by
    have ht : p.sum = r.sum + t.sum := by rw [← List.sum_append,h.preserve.1]
    rw [ht,List.sum_append,List.sum_append,sum_scaled,sum_scaled,sum_scaled,hu.1,
      smul_add,smul_add,smul_add]
    calc
      _ = (α • x + β • x) + (α • r.sum + (β • q.sum + α • t.sum)) := by rw [hx]
      _ = _ := by ac_rfl
  rw [hfinal,Pi.add_apply]
  apply le_add_of_nonneg_left
  have hy := (h.supply.append h.tail).finish hi
  rw [h.preserve.1] at hy
  exact mul_nonneg hα hy

end Shelf
end VASS.Linear.Ledger
