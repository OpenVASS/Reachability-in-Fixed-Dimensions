import Proofs.Upper.SplitRequest.Prefix

/-! On exact rows the payment section sees the right balance even
after the preceding supply section has been pooled. The magnitude
bound applies to the selected movements and the small payments together. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K E L k : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t f g : List (Stock d)}
    {C : Visit d P} {cs ds es us vs : List (Visit d P)} {α : ℝ}

theorem SplitPlan.allowance (h : SplitPlan G A T R n K E a b x α cs ds p q r) :
    travel Finset.univ (moves ds++q) ≤ ((requestCost d K n + smallFee d n K E:ℕ):ℝ)*α := by
  rw [travel_append,Nat.cast_add,add_mul]
  exact add_le_add h.movement h.small

theorem SplitPlan.aligned (h : SplitPlan G A T R n K E a b x α cs (us++vs++es) p (f++g) r)
    (hl : f.length = (us++vs).length) :
    ∀ k, ∀ i ∈ R, 0 ≤ (x+(moves us++pooled vs).sum) i +
      ((pooled es).take k).sum i + f.sum i + (g.take k).sum i :=
  prefix_payment h.supply hl

theorem SplitPlan.finish (h : SplitPlan G A T R n K E a b x α cs ds p q r) :
    ∀ i ∈ T, (moves cs).sum i = (moves ds++q).sum i := by
  intro i hi
  rw [← h.account.1,List.sum_append,Pi.add_apply,h.split.zero i hi,add_zero]

end VASS.Ordinary.Raw.Terminal.Retain
