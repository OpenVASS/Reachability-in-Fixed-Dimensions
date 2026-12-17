import Statements.VisitCredit
import Proofs.Upper.StockCredit.Theorem
import Proofs.Upper.FailedSelection.Lists

/-! All outstanding returns fit a single site at the original visit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {c b : Stock d} {f g s t a m u' v' p' q' r' : List (Stock d)}
    {α β : ℝ}

theorem sum_admitted {L : ℕ} {I : Letter d L} (h : ∀ z ∈ v, I.admits z) :
    I.admits v.sum := by
  induction v with
  | nil => exact Conic.zero _
  | cons y v ih =>
    rw [List.sum_cons]
    exact Conic.add (h _ List.mem_cons_self) (ih (fun _ hh => h _ (List.mem_cons_of_mem _ hh)))

theorem visit_credit : VisitCredit := by
  intro d L M T k G A C H D x y c α p u v ts hc ht hm hs h hb hv hy hz
  let w := C.moves.sum - u.sum
  have ha : Preserves C.moves ([w]++u) := by
    have hh : Preserves (u++[w]) ([w]++u) := by
      rw [Preserves,List.sum_append,List.sum_append,expense_append,expense_append]
      exact ⟨add_comm ..,(add_comm ..).le⟩
    exact hb.2.trans hh
  have hpay := h.pool ha hy hz
  have hz' : C.letter.admits ([w]++v).sum := by
    rw [List.sum_append,List.sum_singleton]
    exact Conic.add hb.1 (sum_admitted hv)
  obtain ⟨Y,hY,hY'⟩ := hc.pool T ht _ hz'
  have hs' : AtPeaks G A (L + visitCap d L L) T C.last C.last [Y] :=
    .cons le_rfl le_rfl hY (.nil le_rfl)
  refine ⟨Y,hs.append (hs'.relax hm le_rfl),?_⟩
  rw [List.map_append,List.map_singleton,hY']
  exact hpay

end VASS.Ordinary.Raw.Terminal.Redemption
