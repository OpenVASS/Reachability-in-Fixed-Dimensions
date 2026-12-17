import Statements.AdvanceStock
import Proofs.Upper.AdvanceSupport.Theorem
import Proofs.Upper.OmitTests.Theorem

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {M : ℕ} {J H : Type}
variable {E : ℕ}

theorem Advance.combine (h : Advance f C T 0 x cs ds p₁ r₁ t₁)
    (g : Advance f C T 0 y cs ds p₂ r₂ t₂)
    (hp : Together p₁ p₂ p) (hc : expense p = expense p₁ + expense p₂) :
    ∃ r t, Advance f C T 0 (x+y) cs ds p r t ∧ Together r₁ r₂ r := by
  obtain ⟨r,hr,he⟩ := h.early.add g.early
  obtain ⟨t,ht,hl⟩ := h.late.add g.late
  refine ⟨r,t,⟨he,hl,?_,?_,?_,?_⟩,hr⟩
  · simpa only [add_zero] using hr.paid h.supply g.supply
  · rw [hr.total,add_add_add_comm]
    exact ht.paid h.tail g.tail
  · rw [List.sum_append,hr.total,ht.total,add_add_add_comm,hp.total,← h.preserve.1,
      ← g.preserve.1,List.sum_append,List.sum_append]
  · rw [expense_append,hc]
    have h₁ := h.preserve.2
    have h₂ := g.preserve.2
    rw [expense_append] at h₁ h₂
    apply le_trans _ (show expense r₁ + expense t₁ + (expense r₂ + expense t₂) ≤
      expense p₁ + expense p₂ from fun i => add_le_add (h₁ i) (h₂ i))
    rw [add_add_add_comm (expense r₁)]
    exact fun i => add_le_add (hr.cost i) (ht.cost i)

theorem CoversCuts.combine (h : CoversCuts T E x p₁ r₁) (g : CoversCuts T E y p₂ r₂)
    (hp : Together p₁ p₂ p) (hr : Together r₁ r₂ r) : CoversCuts T E (x+y) p r := by
  intro u hu i hi
  obtain ⟨u₁,u₂,h₁,h₂,ht⟩ := hp.cut hu
  rw [ht.total,hr.total,mass_add,Pi.add_apply,Pi.add_apply,Pi.add_apply,
    add_add_add_comm (x i),add_add_add_comm (r₁.sum i),mul_add]
  exact add_le_add (h _ h₁ _ hi) (g _ h₂ _ hi)

theorem mass_scale (T : Finset (Fin d)) (α : ℝ) (x : Stock d) :
    mass T (α • x) = α * mass T x := by
  simp [mass,Finset.mul_sum]

theorem CoversCuts.scale (h : CoversCuts T E x p r) (ha : 0 ≤ α) :
    CoversCuts T E (α • x) (scaled α p) (scaled α r) := by
  intro u hu i hi
  obtain ⟨u',hu',rfl⟩ := List.prefix_map_iff.mp hu
  rw [← scaled,sum_scaled,sum_scaled,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
    mass_scale,smul_eq_mul,smul_eq_mul,smul_eq_mul,← mul_add,← mul_add,mul_left_comm (E : ℝ)]
  exact mul_le_mul_of_nonneg_left (h _ hu' _ hi) ha

end VASS.Linear.Ledger
