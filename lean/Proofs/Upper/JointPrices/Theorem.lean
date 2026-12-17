import Statements.ArbitraryHigh
import Proofs.Upper.JointPrices.Induction

namespace VASS.Ordinary.Travel.Pricing

open Span

theorem arbitrary_high : ArbitraryHigh := by
  intro d I J K O _ _ _ _ _ X G s U A m hrd hn
  obtain ⟨ha,hh⟩ := joint_prices (K:=K) (O:=O) A m hrd
  let C := Joint.bound m A.width
  have h := Joint.limits hrd
  have hc : 0 < C := h.pos
  have hu : C ≤ C^4 := h.up (by decide)
  constructor
  · intro hx
    have hf := hx.bill_nonneg A.precision
    have hy := ha hx.card.le hx hn
    have hg := le_max_right (X.cost s) 0
    obtain ⟨H,hd,hs⟩ := hy.subdivision hc.le
    refine ⟨max_le ((hy.loss hc).trans (mul_le_mul_of_nonneg_right hu hf))
      (mul_nonneg (hc.le.trans hu) hf),H,hd,hs.trans ?_⟩
    rw [mul_add,mul_add,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((sq C).ge.trans (h.pow (by decide))) hf) (mul_le_mul_of_nonneg_right hu hg)
  intro b P hb hx hp he
  have hf := hx.initial_nonneg P A.precision
  have hl := hh (Nat.lt_succ_of_le hx.card.le) (hx.weaken hb) hn hp he
  refine ⟨max_le (hl.trans (mul_le_mul_of_nonneg_right hu hf))
    (mul_nonneg (hc.le.trans hu) hf),?_⟩
  have ht (i) (hi : i ∈ P) : 1 ≤ (X s.last).price i :=
    (he i hi).trans (hx.toFollows.root_le (hp hi) hx.good.lo_mem hx.good.last_mem
      (mem_times.mp hx.good.last_mem).1)
  have hh' : HighBelow d I J K O A m C U.card := fun h' => hh (h'.trans (Nat.lt_succ_of_le hx.card.le))
  simpa only [one_mul,add_comm (max (X.cost s) 0)] using
    h.positive_output hh' hx hn hp hb he (show P ⊆ P from fun _ hi => hi) le_rfl ht

end VASS.Ordinary.Travel.Pricing
