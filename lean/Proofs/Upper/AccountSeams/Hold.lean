import Statements.AccountSeams
import Proofs.Upper.CommonPrices.Theorem

namespace VASS.Linear.Timeline

open Finset

variable {I K : Type} {F W : Account I} {t h : ℕ} {i : I} {y : I → ℝ}
    {date : K → ℕ} {c : K → I → ℝ} {x : K → ℝ}

namespace Account

theorem Pays.order [Fintype K] (hf : F.Pays h date c x) : F.Ordered h :=
  ⟨hf.left,hf.right,fun _ _ => hf.ordered (Nat.le_succ _)⟩

noncomputable def hold (F : Account I) (h t : ℕ) (i : I) :=
  if t+1 < h ∧ F.rate t i ≠ F.rate (t+1) i then 0 else F.output t i

noncomputable def stitch (F : Account I) (h : ℕ) : Account I where
  input
    | 0 => F.input 0
    | t+1 => F.hold h t
  output := F.hold h
  rate := F.rate

theorem stitch_succ (F : Account I) (h t : ℕ) :
    (F.stitch h).input (t+1) = F.hold h t := rfl

theorem Ordered.nonneg (hf : F.Ordered h) (ht : t < h) : 0 ≤ F.hold h t := by
  intro i
  change 0 ≤ F.hold h t i
  unfold hold
  split
  · exact le_rfl
  exact hf.right t ht i

theorem Ordered.stitch (hf : F.Ordered h) : (F.stitch h).Ordered h := by
  refine ⟨?_,fun _ ht => hf.nonneg ht,hf.rate⟩
  rintro (_|t) ht
  · exact hf.left 0 ht
  exact hf.nonneg (Nat.lt_of_succ_lt ht)

theorem Ordered.le (hf : F.Ordered h) (hy : F.Capped h y) (ht : t < h) :
    F.hold h t ≤ y := by
  intro i
  unfold hold
  split
  · exact (hf.right t ht i).trans ((hy t ht).2 i)
  exact (hy t ht).2 i

theorem Ordered.cap (hf : F.Ordered h) (hy : F.Capped h y) : (F.stitch h).Capped h y := by
  intro t ht
  refine ⟨?_,hf.le hy ht⟩
  cases t with
  | zero => exact (hy 0 ht).1
  | succ t => exact hf.le hy (Nat.lt_of_succ_lt ht)

theorem Ordered.seam_eq (hf : F.Ordered h) (ht : t+1 < h) (i : I) :
    |F.hold h t i - F.output t i| + |F.hold h t i - F.input (t+1) i| = F.seam t i := by
  by_cases he : F.rate t i = F.rate (t+1) i
  · simp [hold,seam,he]
  simp [hold,seam,he,ht,abs_of_nonneg (hf.right _ (Nat.lt_of_succ_lt ht) i),
    abs_of_nonneg (hf.left _ ht i)]

end Account

end VASS.Linear.Timeline
