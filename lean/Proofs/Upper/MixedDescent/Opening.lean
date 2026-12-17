import Proofs.Upper.MixedDescent.Theorem

/-! Bound all future changes from the entry cap. Multiplicities are
counted before the first simultaneous scan. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget Bounds

def opening (d K : ℕ) := K + ScanState.opening d (quota d K) K

theorem opening_bound (a : ℕ) : ∃ c, ∀ d L, d ≤ L →
    opening d (elementary a L) ≤ elementary c L := by
  obtain ⟨z,hz⟩ := Outer.count_budget
  have f := elementary_start (id : ℕ → ℕ)
  have k := f.elementary a
  have r := (f.add k).elementary z
  have q := (((Within.const 2).mul (k.add (.const 1))).add (.const 2)).add r
  have u := ((Within.const 2).mul f).add (.const 1)
  obtain ⟨c,hc⟩ := k.add (k.mul ((q.add (.const 2)).mul u))
  refine ⟨c,?_⟩
  intro d L hd
  let K := elementary a L
  have hb := (hz d K).trans (elementary_mono z (Nat.add_le_add_right hd K))
  have hq : quota d K ≤ 2*(K+1)+2+elementary z (L+K) :=
    Nat.add_le_add_left hb _
  have hu : Pending.unitCost d ≤ 2*L+1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left K
    (Nat.mul_le_mul (Nat.add_le_add_right hq 2) hu)) K) (hc L)

theorem initial_weight {d K : ℕ} (t : Tree d (Job d)) (e : Entry)
    (h : (t.body Job.visit).size ≤ K) (he : e.cap = K) :
    t.weight (fee e K) ≤ opening d K := by
  have hc := (Nat.le_add_right ..).trans ((Tree.counts t Job.visit).trans h)
  rw [weight_eq,he]
  apply (Pending.initial_le _ _).trans
  rw [List.length_map]
  exact (Nat.mul_le_mul_right _ hc).trans (Nat.le_add_left ..)

end VASS.Ordinary.Raw.Terminal.Mixed
