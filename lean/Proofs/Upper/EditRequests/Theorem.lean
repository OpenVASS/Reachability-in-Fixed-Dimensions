import Proofs.Upper.EditRequests.Opposition

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U V : Type} {i : I} {j : J} {u : U} {h t r n L M : ℕ}
    {T : ℕ → Finset I} {s : Finset ℕ} {w : List U} {f : U → Move I J}

theorem Request.before (hw : Request h T f w)
    (hs : ∀ u i, i ∉ T (f u).time → (f u).stock i = 0) (ht : t < h) (hi : i ∉ T t) :
    debit f w t i ≤ 0 := by
  refine le_trans (le_of_eq ?_) (hw.tested t ht i hi)
  unfold debit
  apply congrArg List.sum
  apply List.map_inj_left.mpr
  intro u _
  by_cases he : (f u).time = t
  · have hz := hs u i (he.symm ▸ hi)
    simp [hz]
  split_ifs <;> first | rfl | omega

theorem Request.end_debit (hw : Request h T f w)
    (ht : ∀ u, (f u).time < h) (i : I) : debit f w h i = 0 := by
  simpa only [debit,ht,if_true] using hw.final i

theorem edit_requests : EditRequests := by
  intro I J U _ _ h n M T f s _ hs ht hx hz hm
  rcases System.alternative (A := Test.rows f T s h n) hm (Test.bounded hx hz) with he|⟨y,hy,he⟩
  · exact Or.inl (Test.extract hs ht he)
  exact Or.inr (Test.opposed hy he)

end VASS.Linear.Edit
