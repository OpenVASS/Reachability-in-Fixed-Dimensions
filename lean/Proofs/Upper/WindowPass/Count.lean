import Statements.WindowPass
import Proofs.Upper.CarryBands.Price

/-! An elementary number of tests per interval is allowed. Only the
entry data determine the resulting count of height steps. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping

def steps (d m h : ℕ) := bandLength d m * Scan.width d (m*h)

theorem steps_bound (a g : ℕ) : ∃ c, ∀ d m n, d ≤ n → m ≤ n →
    let h := elementary g n + 1
    a*h*(steps d m h + 1) + a ≤ elementary c n := by
  have f := elementary_start (id : ℕ → ℕ)
  have h := (f.elementary g).add (.const 1)
  have base := ((Within.const 4).mul f).add (.const 8)
  have left := base.pow ((f.add f).mul f)
  have right := base.pow (f.mul h)
  obtain ⟨c,hc⟩ := (((Within.const a).mul h).mul ((left.mul right).add (.const 1))).add (.const a)
  refine ⟨c,?_⟩
  intro d m n hd hm k
  have pow (x y : ℕ) (h : x ≤ y) : Scan.width d x ≤ Scan.width n y := by
    apply (Scan.width_mono d h).trans
    exact Nat.pow_le_pow_left (by omega : 4*d+8 ≤ 4*n+8) _
  have e : steps d m k ≤ steps n n k := Nat.mul_le_mul
    (pow _ _ (Nat.mul_le_mul (Nat.add_le_add hd hd) hm)) (pow _ _ (Nat.mul_le_mul_right k hm))
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left (a*k) (Nat.succ_le_succ e)) a).trans (hc n)

theorem step_price (a g : ℕ) : ∃ c, ∀ d m n k L, d ≤ n → m ≤ n →
    let h := elementary g n + 1
    ScanLimit a k h (steps d m h+1) L ≤ scanPrice c k n L := by
  obtain ⟨c,hc⟩ := steps_bound a g
  refine ⟨c,?_⟩
  intro d m n k L hd hm h
  apply le_trans _ (iterate_nat_le (le_F k) (hc d m n hd hm) (n+L))
  rw [iterate_add_apply]
  apply iterate_nat_mono (F_mono k)
  have := iter_grows (F_ge k) a (n+L)
  omega

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
