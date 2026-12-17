import Proofs.Upper.FinalRequest.Theorem
import Proofs.Upper.SplitRequest.Theorem

/-! Request the whole old exit. The small payment has nonpositive total on every retained test, and the large payment is silent there in total. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L E : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t : List (Stock d)}
    {C : Visit d P} {cs ds : List (Visit d P)} {α : ℝ}

theorem final_split : FinalSplit := by
  obtain ⟨c,hc⟩ := split_residual
  refine ⟨c,?_⟩
  intro d P n a b K G A T R x cs α E hk hr hR hv hn hp ha hl hx hy
  have last : Request T R (x+(moves cs).sum) (x+(moves cs).sum) :=
    ⟨fun i hi => hp _ (List.prefix_refl _) i hi,fun _ _ => le_rfl,fun _ _ => rfl⟩
  obtain ⟨y,hreq,_,go⟩ := final_request G A T R K hk hr hR a b cs x α _ hv hp ha hl last hy
  obtain ⟨ds,p,hd,h,hdp,hg,ht,hex,heq⟩ := go x hreq.reduced
  have hm : travel Finset.univ (moves ds) ≤ requestCost d K n * α := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (requestCost.mono hn)) ha)
    linarith only [ht,travel_nonneg Finset.univ (moves ds)]
  have hu := h.physical_bound hp hx hy hm
  obtain ⟨q,r,hs⟩ := hc d n (columnBound d P) Visit.letter Letter.generates T R cs p
    hR (letter_columns d P) hn h.debts h.signs
  have hb : ∀ k, ∀ i ∈ R,
      (moves (cs.take k)).sum i = (moves (ds.take k)).sum i + (q.take k).sum i := by
    intro k i hi
    rw [← (heq k).1,List.sum_append,Pi.add_apply,prefix_fixed hs.fixed k i hi]
  have plan : SplitPlan G A T R n K E a b x α cs ds p q r :=
    ⟨hd,h,hdp,hg,hs,hm,small_bound hs hu,transfer_split hs h.account,hb,prefix_supply hR hp hb⟩
  have hx' (i) (hi : i ∈ T) : (moves cs).sum i ≤ (moves ds).sum i :=
    le_of_add_le_add_left (hex i hi : x i + _ ≤ x i + _)
  refine ⟨ds,p,q,r,plan,hx',?_⟩
  intro i hi
  have he := plan.finish i hi
  rw [List.sum_append,Pi.add_apply] at he
  linarith only [he,hx' i hi]

end VASS.Ordinary.Raw.Terminal.Retain
