import Proofs.Upper.SegmentPrice.Segment
import Proofs.Upper.FaceResidual.Fee

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Linear.Grouping

variable {d n k m D H : ℕ} {T R O U : Finset (Fin d)} {V : Space d}
    {x y z : Stock d} {p q u v w : List (Stock d)} {α β δ s M F J : ℝ} {i : Fin d}
    {f : Fin n → Stock d} {ρ : ℕ → Stock d} {a b : ℕ → ℝ}

theorem segment_price : SegmentPrice := by
  intro d n K V T U x f ρ s u v w M h hu he hm hr hhigh
  have hp := h.paid.sub hu
  have hc := segment_cover (by rwa [← he] : Ledger.Paid U x (u++v++w)) hm hr
  rw [← he] at hc
  have hb := h.bound _ _ _ _ _ hu (hc.sample hp hm) (h.priced.segment he hhigh)
  dsimp only at hb
  rw [← hc.ofFn] at hb
  simp only [travel_append,weighted_travel (le_refl (0:ℝ)),weighted_travel zero_le_one,
    List.sum_append,sum_scaled,zero_smul,one_smul,zero_mul,one_mul,zero_add,add_zero] at hb
  have h₁ : mass U (x+u.sum) ≤ M := by simpa using hr _ List.nil_prefix
  have h₂ := hr v (List.prefix_refl v)
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact add_le_add (add_le_add (by linarith only [h₁,h₂]) le_rfl) le_rfl

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
