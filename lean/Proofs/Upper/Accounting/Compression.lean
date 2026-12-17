import Proofs.Upper.Accounting.Rounds

/-! Compressing the change counts into one hierarchy call. -/

namespace VASS.Budget

open Function Ordinary

/-- A common lower cutoff for all levels with the same local constants. -/
def tailSize (b : ℕ) := (b+2)+(b+2)+(b+2)

theorem four_factors {a b c d z : ℕ} (ha : a ≤ z) (hb : b ≤ z)
    (hc : c ≤ z) (hd : d ≤ z) : a*b*c*d ≤ F 2 (F 2 z) := by
  rw [Nat.mul_assoc (a*b)]
  exact F_two_mul (F_two_mul ha hb) (F_two_mul hc hd)

theorem Paid.pack {k a t n x y z : ℕ} {R : Estimate} (h : Paid k a t R)
    (e : VASS.Budget.loops R n x y) (ha : a ≤ z) (hn : n ≤ z) (hx : x ≤ z) (ht : t ≤ z) :
    y ≤ F (k+1) (F 2 (F 2 z)) := by
  apply (h.loops n e hx ht).trans
  exact iter_both (i := k) (j := k) (a := a*n*n*n) (b := F 2 (F 2 z)+1) le_rfl (Nat.le_succ_of_le (four_factors ha hn hn hn))
    ((le_F 2 z).trans (le_F 2 _))

theorem absorb_count {k b N z : ℕ} (hk : 2 ≤ k) (hz : tailSize b ≤ z)
    (hN : N ≤ (F k)^[b+2] z) : F 2 (F 2 N) ≤ F (k+1) z := by
  apply le_trans (b := (F k)^[2+(b+2)] z)
  · rw [iterate_add_apply]
    exact iter_both (a := 2) (b := 2) (i := 2) (x := N) hk le_rfl hN
  · exact iterate_nat_le (le_F k) (show 2+(b+2) ≤ z+1 by unfold tailSize at hz;omega) _

theorem block_small {k : ℕ} (hk : 3 ≤ k) (b z : ℕ) :
    block b z ≤ (F k)^[b+2] z := iter_both hk (by omega) le_rfl

theorem level_two {b x y z : ℕ} (h : internal b 2 x y) (hx : x ≤ z)
    (hz : tailSize b ≤ z) : y ≤ (F 3)^[b+2] z := by
  let A := block b x
  let U := block b z
  have hu : z ≤ U := grow _ _ _
  have ha : A ≤ U := iterate_nat_mono (F_mono _) b hx
  have hb : b ≤ U := (show b ≤ z by unfold tailSize at hz;omega).trans hu
  have hg := (plain_paid (k := 2) le_rfl hb).round (elementary_paid le_rfl hb ha)
  have hn := elementary_mono b ha
  have hv : U ≤ elementary b U := (Nat.le_add_right U b).trans (elementary_ge b U)
  have he := hg.pack h (z := elementary b U) ((hz.trans hu).trans hv) hn (ha.trans hv) hv
  have hN : elementary b U ≤ (F 2)^[b+2] U :=
    plain_paid le_rfl hb le_rfl le_rfl le_rfl
  have h₂ := absorb_count le_rfl (hz.trans hu) hN
  rw [Nat.add_comm b 2,iterate_add_apply]
  exact he.trans (F_mono 3 h₂)

end VASS.Budget
