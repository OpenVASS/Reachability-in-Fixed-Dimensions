import Statements.PaidSections
import Proofs.Upper.SupplyStock.Gain

/-! Account for the large residual separately from the assigned suffix.
Only its total can enter the stock calculation. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P n K E B a b j k l : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {x y z : Stock d} {p q r t f g w m u : List (Stock d)}
    {C : Visit d P} {cs ds es fs us vs : List (Visit d P)} {α s : ℝ}
    {Ω : Finset (Letter d P)}


namespace Sections

theorem allowance (hs : Sections G A R D n K E a b x s cs us es fs f g p q r) :
    travel Finset.univ (moves fs++f++g) ≤
      ((requestCost d K n + smallFee d n K E:ℕ):ℝ)*s := by
  have hc := hs.cost
  rw [List.append_assoc (moves fs++f++g),travel_append] at hc
  exact (le_add_of_nonneg_right (travel_nonneg _ _)).trans hc

theorem entrance (hs : Sections G A R D n K E a b x s cs us es fs f g p q r) :
    x+(moves (cs++us++es)).sum = x+(moves fs++f++g++p++q).sum+r.sum := by
  rw [← hs.account.1,List.sum_append,add_assoc]

theorem free_order (hs : Sections G A R D n K E a b x s cs us es fs f g p q r)
    (hy : ∀ i ∈ T \ R, ((requestCost d K n + smallFee d n K E:ℕ):ℝ)*s ≤ x i) :
    FreeOrder (T \ R) x (moves fs) := by
  intro i hi
  have he := (le_travel (Finset.mem_univ i) _).trans (hs.allowance.trans (hy _ hi))
  rw [expense_append,expense_append,Pi.add_apply,Pi.add_apply] at he
  have hf : 0 ≤ expense f i := expense_nonneg _ _
  have hg : 0 ≤ expense g i := expense_nonneg _ _
  have hm := (neg_le_abs ((moves fs).sum i)).trans (abs_sum (moves fs) i)
  linarith only [he,hf,hg,hm]

theorem pooled_account (hs : Sections G A R D n K E a b x s cs us es fs f g p q r)
    (hv : Visits G A k l vs)
    (hc : Preserves (moves fs++f++g++p++q++pooled vs) (moves fs++m++t)) :
    Preserves (moves (cs++us++es++vs)) (moves fs++m++t++r) := by
  rw [moves_append (cs++us++es)]
  apply (hs.account.append hv.coarsens.1.preserves).trans
  apply Preserves.trans _ (hc.append (Preserves.refl r))
  constructor
  · simp only [List.sum_append]
    ac_rfl
  simp only [expense_append]
  exact le_of_eq (by ac_rfl)

theorem adjust_account (hs : Sections G A R D n K E a b x s cs us es fs f g p q r)
    (hv : Visits G A k l vs)
    (hc : Preserves (moves fs++f++g++p++q++[r.sum]++pooled vs) m) :
    Preserves (moves (cs++us++es++vs)) m := by
  rw [moves_append (cs++us++es)]
  exact (hs.account.append hv.coarsens.1.preserves).trans
    ((((Preserves.refl _).append (Preserves.single r)).append (Preserves.refl _)).trans hc)

end Sections
end VASS.Ordinary.Raw.Terminal.Retain
