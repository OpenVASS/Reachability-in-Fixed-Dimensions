import Statements.PartialAdvance
import Proofs.Upper.AdvanceStock.Theorem

/-! Mix plans which use the same old entrance. The auxiliary stock is
spent only on the early sections. The late parts use convex shares of
the old entrance and are merged at their original positions. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}

namespace Credit

theorem join (h : Advance f C T b x cs ds p₁ r₁ t₁)
    (g : Advance f C T (b+r₁.sum) y cs es p₂ r₂ t₂) :
    ∃ t, Advance f C T b (x+y) cs (ds++es) (p₁++p₂) (r₁++r₂) t := by
  obtain ⟨t,ht,hl⟩ := h.late.add g.late
  refine ⟨t,h.early.append g.early,hl,h.supply.append g.supply,?_,?_⟩
  · rw [List.sum_append,add_add_add_comm]
    exact ht.paid h.tail g.tail
  apply (h.preserve.append g.preserve).trans
  constructor
  · rw [List.sum_append,ht.total,List.sum_append,List.sum_append,List.sum_append,List.sum_append,
      add_add_add_comm r₁.sum r₂.sum]
  · simp only [expense_append]
    rw [add_add_add_comm (expense r₁) (expense t₁)]
    exact fun i => add_le_add le_rfl (ht.cost i)

theorem mix (h : Advance f C T b x cs ds p r₁ t₁)
    (g : Advance f C T (ε • (b+r₁.sum)) x cs es p r₂ t₂)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (he : α+β=1) (hk : β*ε=α) :
    ∃ t, Advance f C T b x cs (ds++es) p (scaled α r₁ ++ scaled β r₂) t := by
  have hle (i) (hi : i ∈ T) : (α • b) i ≤ b i := by
    exact mul_le_of_le_one_left (h.supply.start hi) (by linarith)
  have h' := h.scale ha
  have g' := g.scale hb
  rw [smul_smul,hk,smul_add] at g'
  obtain ⟨t,ht⟩ := join (h'.more hle) (g'.more (c := b+(scaled α r₁).sum)
    (by rw [sum_scaled]; exact fun i hi => add_le_add (hle i hi) le_rfl))
  rw [← add_smul,he,one_smul] at ht
  exact ⟨_,{ht with preserve := (Preserves.weighted ha hb he).trans ht.preserve}⟩

theorem fraction (h : Advance f C T b x cs ds p r t)
    (ho : Assigned f C cs p) (hp : Paid T x p) (ha : 0 ≤ α) (ha' : α ≤ 1) :
    ∃ t', Advance f C T (α • b) x cs ds p (scaled α r) t' := by
  let β := 1 - α
  have hb : 0 ≤ β := sub_nonneg.mpr ha'
  have he : α + β = 1 := by unfold β;ring
  have h' := h.scale ha
  obtain ⟨t',ht',ht⟩ := h'.late.add (ho.scale hb)
  refine ⟨t',h'.early,ht,h'.supply,?_,?_⟩
  · have hw := ht'.paid h'.tail (hp.scale hb)
    rw [add_right_comm,← add_smul,he,one_smul] at hw
    exact hw
  apply (Preserves.weighted ha hb he).trans
  apply (h'.preserve.append (Preserves.refl _)).trans
  constructor
  · rw [List.sum_append,ht'.total,List.sum_append,List.sum_append,add_assoc]
  · rw [expense_append,expense_append,expense_append,add_assoc]
    exact fun i => add_le_add le_rfl (ht'.cost i)

end Credit
end VASS.Linear.Ledger
