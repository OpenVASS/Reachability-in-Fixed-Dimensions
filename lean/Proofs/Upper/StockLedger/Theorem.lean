import Proofs.Upper.StockLedger.Together

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}

namespace Assigned

theorem push (h : Assigned f C ds p) (ha : a ∈ ds) (hv : Conic (C (f a)) v) :
    ∃ q, Assigned f C ds q ∧ Preserves (v::p) q := by
  induction h with
  | nil => contradiction
  | @cons y x ds p hx h ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · refine ⟨_,.cons (hv.add hx) h,by simp [add_assoc],?_⟩
      rw [expense_cons,expense_cons,expense_cons,← add_assoc]
      intro i
      exact add_le_add (abs_add_le (v i) (x i)) le_rfl
    obtain ⟨q,hq,he⟩ := ih ha
    refine ⟨_,.cons hx hq,?_,?_⟩
    · rw [List.sum_cons,he.1,List.sum_cons,List.sum_cons,List.sum_cons,add_left_comm]
    · rw [expense_cons,expense_cons,expense_cons,add_left_comm]
      exact fun i => add_le_add le_rfl (he.2 i)

theorem relocate (h : Assigned f C cs p) (hs : Greedy.Uses f S cs)
    (hf : Greedy.Full f S ds) : ∃ r, Assigned f C ds r ∧ Preserves p r := by
  induction h with
  | nil =>
    refine ⟨_,zero f C ds,by simp,?_⟩
    clear hf
    induction ds with
    | nil => exact le_rfl
    | cons a ds ih =>
      have hz : variation (0 : Stock d) = 0 := by ext;simp [variation]
      rw [List.map_cons,expense_cons,hz,zero_add]
      exact ih
  | @cons a v cs p hv _ ih =>
    obtain ⟨r,hr,he⟩ := ih (fun _ h => hs _ (List.mem_cons_of_mem _ h))
    obtain ⟨a',ha',he'⟩ := hf _ (hs _ List.mem_cons_self)
    obtain ⟨t,ht,hg⟩ := hr.push ha' (v := v) (by rwa [he'])
    exact ⟨_,ht,(he.cons v).trans hg⟩

end Assigned

theorem stock_ledger : StockLedger := by
  intro d X I f S C cs ds p q hu hf hp hq
  obtain ⟨r,hr,he⟩ := Assigned.relocate hp hu hf
  obtain ⟨t,ht,ha⟩ := hr.add hq
  refine ⟨r,t,hr,ht,ha,he,(he.append (.refl _)).trans ht.preserves,?_⟩
  intro T x b hpaid hb
  have hfree := (FreeOrder.reserve hb).replace he
  rw [add_sub_assoc,add_comm]
  exact ht.paid hfree.paid hpaid

end VASS.Linear.Ledger
