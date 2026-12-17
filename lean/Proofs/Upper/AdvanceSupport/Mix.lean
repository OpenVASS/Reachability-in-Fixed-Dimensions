import Proofs.Upper.AdvanceSupport.Scale

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

theorem weighted_order (ha : 0 ≤ α) (h : x ≤ y) : α • x ≤ α • y :=
  fun i => mul_le_mul_of_nonneg_left (h i) ha

theorem Advance.scale (h : Advance f C T b x cs ds p r t) (ha : 0 ≤ α) :
    Advance f C T (α • b) (α • x) cs ds (scaled α p) (scaled α r) (scaled α t) := by
  refine ⟨h.early.scale ha,h.late.scale ha,h.supply.scale ha,?_,?_,?_⟩
  · rw [sum_scaled,← smul_add]
    exact h.tail.scale ha
  · rw [List.sum_append,sum_scaled,sum_scaled,← smul_add,← List.sum_append,h.preserve.1,sum_scaled]
  · rw [expense_append,expense_scaled ha,expense_scaled ha,← smul_add,
      ← expense_append,expense_scaled ha]
    exact weighted_order ha h.preserve.2

theorem Preserves.weighted (ha : 0 ≤ α) (hb : 0 ≤ β) (he : α+β=1) :
    Preserves p (scaled α p ++ scaled β p) := by
  constructor
  · rw [List.sum_append,sum_scaled,sum_scaled,← add_smul,he,one_smul]
  · rw [expense_append,expense_scaled ha,expense_scaled hb,← add_smul,he,one_smul]

theorem Advance.join (h : Advance f C T b 0 cs ds p₁ r₁ t₁)
    (g : Advance f C T (b+r₁.sum) 0 cs es p₂ r₂ t₂) :
    ∃ t, Advance f C T b 0 cs (ds++es) (p₁++p₂) (r₁++r₂) t := by
  obtain ⟨t,ht,hl⟩ := h.late.add g.late
  refine ⟨t,h.early.append g.early,hl,h.supply.append g.supply,?_,?_⟩
  · rw [List.sum_append,zero_add]
    simpa only [zero_add] using ht.paid h.tail g.tail
  apply (h.preserve.append g.preserve).trans
  constructor
  · rw [List.sum_append,ht.total,List.sum_append,List.sum_append,List.sum_append,List.sum_append,
      add_add_add_comm r₁.sum r₂.sum]
  · simp only [expense_append]
    rw [add_add_add_comm (expense r₁) (expense t₁)]
    exact fun i => add_le_add le_rfl (ht.cost i)

theorem Advance.more (h : Advance f C T b x cs ds p r t) (hc : ∀ i ∈ T, b i ≤ c i) :
    Advance f C T c x cs ds p r t := {h with supply := h.supply.mono hc}

theorem Advance.mix (h : Advance f C T b 0 cs ds p r₁ t₁)
    (g : Advance f C T (ε • (b+r₁.sum)) 0 cs es p r₂ t₂)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (he : α+β=1) (hk : β*ε=α) :
    ∃ t, Advance f C T b 0 cs (ds++es) p (scaled α r₁ ++ scaled β r₂) t := by
  have hle (i) (hi : i ∈ T) : (α • b) i ≤ b i := by
    exact mul_le_of_le_one_left (h.supply.start hi) (by linarith)
  have h' := h.scale ha
  have g' := g.scale hb
  rw [smul_zero] at h'
  rw [smul_zero,smul_smul,hk,smul_add] at g'
  obtain ⟨t,ht⟩ := (h'.more hle).join (g'.more (c := b+(scaled α r₁).sum)
    (by rw [sum_scaled]; exact fun i hi => add_le_add (hle i hi) le_rfl))
  exact ⟨_,{ht with preserve := (Preserves.weighted ha hb he).trans ht.preserve}⟩

end VASS.Linear.Ledger
