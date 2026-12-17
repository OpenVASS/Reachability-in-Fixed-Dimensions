import Proofs.Upper.RetainStock.First

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

abbrev pooled (cs : List (Visit d P)) := cs.map fun C => C.moves.sum

theorem paid_coarsen (hc : Coarsens p q) (hp : Ledger.Paid T x p) : Ledger.Paid T x q := by
  intro u hu i hi
  obtain ⟨v,hv,he⟩ := hc.cut hu
  rw [he]
  exact hp _ hv _ hi

theorem expense_neg (h : ∀ v ∈ r, v i ≤ 0) : expense r i + r.sum i = 0 := by
  induction r with
  | nil => simp
  | cons v r ih =>
    specialize ih (fun w hw => h w (List.mem_cons_of_mem v hw))
    have ht : variation v i = -v i := abs_of_nonpos (h _ List.mem_cons_self)
    rw [expense_cons,List.sum_cons,Pi.add_apply,Pi.add_apply,ht]
    linarith

/-- The position of each payment is arbitrary among occurrences of
the corresponding letter. The supply w can be zero on R. -/
theorem Changes.pay (h : Changes R cs us r) (hu : Greedy.Uses Visit.letter Ω cs)
    (hf : Greedy.Full Visit.letter Ω ds) (hd : Visits G A b c ds)
    (hp : Ledger.Paid T (x+(moves cs).sum) (moves ds))
    (hw : ∀ i ∈ T, 0 ≤ w i)
    (hb : ∀ i ∈ T \ R, expense r i + r.sum i ≤ 2*w i) :
    ∃ t, Assigned Visit.letter Letter.generates ds t ∧
      Ledger.Paid T (x+(moves us).sum+w) t ∧ Preserves (r++moves ds) t := by
  have ha : Assigned Visit.letter Letter.generates ds (pooled ds) := hd.coarsens.2
  obtain ⟨s,t,_,_,hat,_,he,ht⟩ := stock_ledger _ _ _ _ _ _ _ hu hf h.debts ha
  refine ⟨t,hat,?_,((Preserves.refl r).append hd.coarsens.1.preserves).trans he⟩
  have e : x+(moves us).sum+w = x+(moves cs).sum+w-r.sum := by
    rw [← h.account.1,List.sum_append]
    abel
  rw [e]
  apply ht _ _ _ (paid_coarsen hd.coarsens.1 hp)
  intro i hi
  by_cases hi' : i ∈ R
  · rw [expense_neg (fun v hv => h.signs v hv i hi')]
    exact mul_nonneg (by norm_num) (hw _ hi)
  exact hb _ (Finset.mem_sdiff.mpr ⟨hi,hi'⟩)

theorem Changes.transfer (h : Changes R cs us r) (ht : Preserves (r++p) t) :
    Preserves (moves cs++p) (moves us++t) := by
  apply (h.account.append (Preserves.refl p)).trans
  rw [List.append_assoc]
  exact (Preserves.refl _).append ht

end Retain
end VASS.Ordinary.Raw.Terminal
