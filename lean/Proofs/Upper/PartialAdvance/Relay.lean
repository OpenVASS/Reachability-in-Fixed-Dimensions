import Statements.LoanRelay
import Proofs.Upper.StockLedger.Theorem

/-! The loan is covered during the supply section. Only the unpaid
difference matters afterwards. The old endpoint equation pays for the
single receiving position, including when the pooled movement is zero. -/

namespace VASS.Linear.Ledger

open Ordered Selection

theorem loan_relay : LoanRelay := by
  intro d X I f C T cs ds a x b y z p q w m v r t he hp hw hy hz ha h₁ h₂
  obtain ⟨w',hwr,hw'⟩ := hw.add ha.early
  have ht : Together [y] [z] [y+z] := .cons .nil
  refine ⟨w',hwr,hw',Conic.add hy hz,?_,?_⟩
  · have hs : q.sum+z = p.sum := by simpa using he.1
    have hw₀ : Paid T (x+q.sum-b) w := by
      intro u hu i hi
      have hh := h₁ u hu i hi
      rw [← hs,Pi.add_apply,Pi.add_apply] at hh
      rw [Pi.sub_apply,Pi.add_apply]
      linarith only [hh]
    have hw₁ := hwr.paid hw₀ ha.supply
    rw [sub_add_cancel] at hw₁
    have hm : Paid T (x+(q++w').sum) m := by
      intro u hu i hi
      have hh := h₂ u hu i hi
      simp only [List.sum_append,← hs,Pi.add_apply] at hh
      simp only [List.sum_append,hwr.total,Pi.add_apply]
      linarith only [hh]

    have hw₂ := (hp.append hw₁).append hm
    have hs' : x+(q++w'++m).sum+(y+z) = x+(p++w++m++[y]).sum+r.sum := by
      simp only [List.sum_append,List.sum_singleton,hwr.total,← hs]
      ac_rfl
    have hy' : Paid T (x+(q++w'++m).sum) [y+z] := by
      apply Paid.single (fun _ hi => hw₂.finish hi)
      rw [hs']
      exact fun _ hi => ha.tail.start hi
    apply (hw₂.append hy').append
    rw [List.sum_append,List.sum_singleton,← add_assoc,hs']
    exact ha.tail
  · apply ((((he.append (Preserves.refl w)).append (Preserves.refl m)).append
      (Preserves.refl [y])).append ha.preserve).trans
    apply Preserves.trans (q := q++(w++r)++m++([y]++[z])++t)
    · constructor
      · simp only [List.sum_append]
        ac_rfl
      simp only [expense_append]
      exact le_of_eq (by ac_rfl)
    exact ((((Preserves.refl q).append hwr.preserves).append (Preserves.refl m)).append
      ht.preserves).append (Preserves.refl t)

end VASS.Linear.Ledger
