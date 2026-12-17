import Proofs.Upper.SplitResidual.Signs
import Proofs.Upper.SplitResidual.Part
import Proofs.Upper.SplitResidual.Bound

/-! Split a list of assigned residuals before collecting equal letters.
The lifted variation bound is exact at all physical coordinates. -/

namespace VASS.Linear.Ledger

open Ordered Selection

theorem split_residual : SplitResidual := by
  obtain ⟨c,hc⟩ := Residual.size
  refine ⟨c,fun d n M => ?_⟩
  intro E X I f C R D cs p hd hm hn hp hs
  obtain ⟨J,fJ,A,L,w,hJ,hL,_,hl,hw,_,rfl,ha⟩ :=
    Ray.represent hm hp (x := 0) (fun _ => le_rfl)
  obtain ⟨B,hb,h⟩ := Residual.rays (hL.le.trans hn)
    (hJ.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hn))) hl hw
  obtain ⟨a,b,rfl,hw₁,hw₂,hz,ht⟩ := Residual.separate (R := R) h
  have hq := Ray.word_add L a b
  have he := Residual.cost_add hw₁ hw₂
  simp only [Ray.sum_word] at hz ht
  have h₀ := Residual.no_change hq he hs (fun _ hi => hz _ (hd hi))
  have h₁ := Residual.fixed hq h₀
  refine ⟨_,_,ha a hw₁.1,ha b hw₂.1,hq,he,h₁,Residual.signs h₁ hs,h₀,hz,?_⟩
  exact ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb.trans (hc d n M)))
    (mass_nonneg (fun _ _ => abs_nonneg _)))

end VASS.Linear.Ledger
