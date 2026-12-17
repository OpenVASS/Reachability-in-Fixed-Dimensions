import Statements.PaySmall
import Proofs.Upper.SplitResidual.Signs

/-! Earlier payments can move to arbitrary matching positions. Keeping the
payments of the section itself in place suffices to preserve every cut
on D. No ordering of the different letters is required. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}




theorem Together.take (h : Together p q r) (k : ℕ) :
    Together (p.take k) (q.take k) (r.take k) := by
  induction h generalizing k with
  | nil => simp; exact .nil
  | cons _ ih =>
    cases k with
    | zero => exact .nil
    | succ k => exact .cons (ih k)

theorem Assigned.divide (h : Assigned f C (cs++ds) p) :
    ∃ u v, p = u++v ∧ Assigned f C cs u ∧ Assigned f C ds v := by
  induction cs generalizing p with
  | nil => exact ⟨[],p,rfl,.nil,h⟩
  | cons a cs ih =>
    cases h with
    | cons ha h =>
      obtain ⟨u,v,rfl,hu,hv⟩ := ih h
      exact ⟨_,_,rfl,.cons ha hu,hv⟩

theorem Preserves.delay (h : Preserves p r) (hs : ∀ v ∈ p, v i ≤ 0)
    (hu : u <+: r) : p.sum i ≤ u.sum i := by
  have hh := debit hu i
  have hc := h.2 i
  rw [h.1] at hh
  rw [Residual.no_credit hs] at hc
  linarith only [hh,hc]

theorem Preserves.cover_partial (h : Preserves (p++q) s) (hu : u <+: s) (i : Fin d) :
    -(expense p i + expense q i) ≤ u.sum i := by
  have hh := debit hu i
  have hc := h.2 i
  rw [expense_append,Pi.add_apply] at hc
  have hg := (neg_le_abs (s.sum i)).trans (abs_sum s i)
  linarith only [hh,hc,hg]

theorem pay_small : PaySmall := by
  intro d X I f S C T D cs ds x p q a hu hf hp hq ha hs hd ho
  obtain ⟨r,hr,he⟩ := hp.relocate hu hf
  obtain ⟨s,ht,hsa⟩ := hr.add hq
  obtain ⟨u,hh,hua⟩ := ha.add hsa
  have hpq := (he.append (Preserves.refl q)).trans ht.preserves
  have hl (k : ℕ) (i) (hi : i ∈ D) :
      p.sum i + (q.take k).sum i ≤ (s.take k).sum i := by
    rw [(ht.take k).total,Pi.add_apply]
    exact add_le_add (he.delay (fun v hv => hs _ hv i hi) (List.take_prefix ..)) le_rfl
  refine ⟨s,u,hsa,hua,hpq,hh,?_,?_,hl⟩
  · intro w hw i hi
    rw [List.prefix_iff_eq_take.mp hw,(hh.take w.length).total,Pi.add_apply]
    by_cases h : i ∈ D
    · linarith only [hd w.length i h,hl w.length i h]
    have hk := ho _ (List.take_prefix w.length a) i (Finset.mem_sdiff.mpr ⟨hi,h⟩)
    rw [Pi.sub_apply,Pi.sub_apply] at hk
    linarith only [hk,hpq.cover_partial (List.take_prefix w.length s) i]
  rw [List.append_assoc]
  exact ((Preserves.refl a).append hpq).trans hh.preserves

end VASS.Linear.Ledger
