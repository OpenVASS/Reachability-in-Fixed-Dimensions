import Proofs.Upper.Family.Dimensions
import Proofs.Upper.Box.Slacks

namespace VASS.Linear.Ordered

variable {d s c N N' : ℕ} {R R' Q Q' : ℝ} {P : Interval d s c}
    {rows : Fin s → Fin d → ℤ}

theorem Report.mono (h : Report P rows N Q) (hn : N ≤ N') (hq : Q ≤ Q') :
    Report P rows N' Q' where
  bound k i := (h.bound k i).trans hn
  active := h.active
  cycles := h.cycles
  ordered := h.ordered
  entry k := (h.entry k).trans hq
  load k := ⟨(h.load k).1,(h.load k).2.trans hq⟩
  change k l e := ⟨(h.change k l e).1,(h.change k l e).2.trans hq⟩

namespace Family

variable {a r t D M : ℕ}

theorem solution_le (ha : a ≤ D) (hr : r ≤ D) (ht : t ≤ D) :
    box (a+t+1) (r+t) M ≤ solutionBound D M :=
  box_mono (by omega) (by omega) le_rfl

theorem dual_le (ha : a ≤ D) (hr : r ≤ D) (ht : t ≤ D) :
    dualSize a r t M ≤ dualSize D D D M :=
  box_mono (by omega) (by omega) le_rfl

theorem report_large (ha : a ≤ D) (hr : r ≤ D) (ht : t ≤ D)
    (hR : 0 ≤ R) (hR' : 0 ≤ R')
    (h : Report P rows (priceSize r (dualSize a r t M) M)
      (priceReading r t (dualSize a r t M) R R')) :
    Report P rows (priceSize D (dualSize D D D M) M)
      (priceReading D D (dualSize D D D M) R R') := by
  have hb := dual_le (M := M) ha hr ht
  apply h.mono (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hb))
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul (Nat.add_le_add hr ht) hb)) hR)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul hr hb)) hR')

end Family
end VASS.Linear.Ordered
