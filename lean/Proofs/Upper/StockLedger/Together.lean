import Proofs.Upper.StockLedger.Paid

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}

namespace Together

theorem total (h : Together p q r) : r.sum = p.sum + q.sum := by
  induction h with
  | nil => simp
  | cons _ ih => simp only [List.sum_cons,ih,add_add_add_comm]

theorem cost (h : Together p q r) : expense r ≤ expense p + expense q := by
  induction h with
  | nil => simp
  | @cons p q r x y _ ih =>
    rw [expense_cons,expense_cons,expense_cons,add_add_add_comm (variation x)]
    intro i
    exact add_le_add (abs_add_le (x i) (y i)) (ih i)

theorem preserves (h : Together p q r) : Preserves (p++q) r :=
  ⟨h.total.trans (List.sum_append ..).symm,by rw [expense_append]; exact h.cost⟩

theorem cut (h : Together p q r) (hu : u <+: r) :
    ∃ u₁ u₂, u₁ <+: p ∧ u₂ <+: q ∧ Together u₁ u₂ u := by
  induction h generalizing u with
  | nil =>
    obtain rfl := List.eq_nil_of_prefix_nil hu
    exact ⟨[],[],List.nil_prefix,List.nil_prefix,.nil⟩
  | cons _ ih =>
    rcases List.prefix_cons_iff.mp hu with rfl|⟨v,rfl,hv⟩
    · exact ⟨[],[],List.nil_prefix,List.nil_prefix,.nil⟩
    obtain ⟨u₁,u₂,h₁,h₂,ht⟩ := ih hv
    exact ⟨_,_,List.cons_prefix_cons.mpr ⟨rfl,h₁⟩,List.cons_prefix_cons.mpr ⟨rfl,h₂⟩,
      .cons ht⟩

theorem paid (h : Together p q r) (hp : Paid T x p) (hq : Paid T y q) :
    Paid T (x+y) r := by
  intro u hu i hi
  obtain ⟨u₁,u₂,h₁,h₂,ht⟩ := h.cut hu
  rw [ht.total,Pi.add_apply,Pi.add_apply,add_add_add_comm]
  exact add_nonneg (hp _ h₁ _ hi) (hq _ h₂ _ hi)

end Together

namespace Assigned

theorem zero (f : X → I) (C : I → Stock d → Prop) (cs : List X) :
    Assigned f C cs (cs.map fun _ => 0) := by
  induction cs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.zero _) ih

theorem add (h : Assigned f C cs p) (g : Assigned f C cs q) :
    ∃ t, Together p q t ∧ Assigned f C cs t := by
  induction h generalizing q with
  | nil => cases g; exact ⟨[],.nil,.nil⟩
  | cons hv _ ih =>
    cases g with
    | cons hw hg =>
      obtain ⟨t,ht,ha⟩ := ih hg
      exact ⟨_,.cons ht,.cons (hv.add hw) ha⟩

end Assigned
end VASS.Linear.Ledger
