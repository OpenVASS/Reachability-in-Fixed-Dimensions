import Statements.SignedPool
import Proofs.Upper.AdvanceSupport.Scale

/-! Place all nonnegative movements in the earlier complete section
and all nonpositive movements in the later one. Both positions remain
assignments of their original letters. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}




theorem OneSided.arrange (hs : OneSided T p) (hu : Greedy.Uses f S cs)
    (hd : Greedy.Full f S ds) (he : Greedy.Full f S es) (ha : Assigned f C cs p) :
    ∃ q r, Assigned f C ds q ∧ Assigned f C es r ∧ Preserves p (q++r) ∧
      (∀ i ∈ T, expense q i ≤ q.sum i) ∧ (∀ i ∈ T, expense r i ≤ -r.sum i) := by
  induction ha with
  | nil =>
    refine ⟨_,_,Assigned.zero f C ds,Assigned.zero f C es,?_,?_,?_⟩
    · constructor
      · rw [List.sum_append]
        simp
      rw [expense_append,expense_zero,expense_zero]
      simp
    · intro i _
      rw [expense_zero]
      simp
    intro i _
    rw [expense_zero]
    simp
  | @cons a v cs p hv ha ih =>
    obtain ⟨q,r,hq,hr,hp,h₁,h₂⟩ :=
      ih (fun _ hv => hs _ (List.mem_cons_of_mem _ hv)) (fun _ hx => hu _ (List.mem_cons_of_mem _ hx))
    have ham := hu _ List.mem_cons_self
    rcases hs v List.mem_cons_self with h|h
    · obtain ⟨a',ha',h'⟩ := hd _ ham
      obtain ⟨q',hq',hp'⟩ := hq.push ha' (v := v) (by rwa [h'])
      refine ⟨q',r,hq',hr,(hp.cons v).trans (hp'.append (Preserves.refl r)),?_,h₂⟩
      intro i hi
      apply (hp'.2 i).trans
      rw [hp'.1,List.sum_cons,expense_cons,Pi.add_apply,Pi.add_apply]
      exact add_le_add (abs_of_nonneg (h i hi)).le (h₁ _ hi)
    obtain ⟨a',ha',h'⟩ := he _ ham
    obtain ⟨r',hr',hp'⟩ := hr.push ha' (v := v) (by rwa [h'])
    refine ⟨q,r',hq,hr',?_,h₁,?_⟩
    · apply (hp.cons v).trans
      apply Preserves.trans _ ((Preserves.refl q).append hp')
      constructor
      · rw [List.sum_append,List.sum_cons,List.sum_cons,List.sum_append,add_left_comm]
      rw [expense_append,expense_cons,expense_cons,expense_append,add_left_comm]
    intro i hi
    apply (hp'.2 i).trans
    rw [hp'.1,List.sum_cons,expense_cons,Pi.add_apply,Pi.add_apply]
    have hz : variation v i = -v i := abs_of_nonpos (h i hi)
    rw [hz]
    linarith only [h₂ i hi]

theorem signed_pool : SignedPool := by
  intro d X I f S C T cs ds es p hu hd he ha hs
  obtain ⟨q,r,hq,hr,hp,h₁,h₂⟩ := hs.arrange hu hd he ha
  refine ⟨_,hq.append hr,hp,?_⟩
  intro x hx hy
  have hq' : Paid T x q := by
    apply FreeOrder.paid
    intro i hi
    linarith only [h₁ i hi,hx i hi]
  apply hq'.append
  apply FreeOrder.paid
  intro i hi
  have h := hy i hi
  rw [← hp.1,List.sum_append,← add_assoc,Pi.add_apply] at h
  linarith only [h,h₂ i hi]

end VASS.Linear.Ledger
