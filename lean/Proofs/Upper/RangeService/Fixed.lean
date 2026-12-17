import Statements.RangeService
import Proofs.Upper.StockService.Eases

/-! Use the same height on every piece. The lower test set is paid by the
given service, while the deleted rows are restored by the variation bound. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d P a b c i j k h B K L N n M : ℕ} {G : List (Arc d)} {C : Chunk d}
  {H : Space d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m u v : List (Stock d)} {T W : Finset (Fin d)} {x y : Stock d} {α β : ℝ}

theorem fixed_eases (ho : OfferedList G C a b m) (hp : Ledger.Paid T x m)
    (he : Ledger.Eases T x m n) (hs : SmallerPieces G C T a (b+1) M h k m) :
    Service G C T x a b M h (n*k) m := by
  have req : Scales.Request d 0 (Scan.width d (n*0+0)) (n*0)
      (fun _ _ => Service G C T x a b M h (n*k) m) := by
    refine serve_eases (A := fun _ => M) (R := fun _ => h) (B := fun _ => k)
      ho hp he monotone_const monotone_const monotone_const ?_
    intro i j R y u hi hij hj hR hu ht hm hf hx
    exact Scales.fixed (hs i j R y u hi hij (Nat.lt_succ_of_le hj) hR hu ht hm hf hx)
      (fun _ _ h => h)
  obtain ⟨_,_,_,h⟩ := req 0 _ 0 le_rfl le_rfl (by simp)
  exact h

end VASS.Ordinary.Raw.Terminal.Outer
