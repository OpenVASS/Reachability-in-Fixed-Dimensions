import Proofs.Upper.Accounting.Compression

/-! A fixed number of hierarchy iterations at every internal level.
The initial call fits a single iteration with elementary argument. -/

namespace VASS.Budget

open Function Ordinary

theorem large_round {b k : ℕ} {R : Estimate} (hk : 3 ≤ k)
    (ih : Paid k (b+2) (tailSize b) R) :
    Paid k (tailSize b) (tailSize b) (round (block b) R) :=
  ih.round ((block_paid hk b _).more (Nat.le_add_right b 2))

theorem internal_paid (b j : ℕ) :
    Paid (j+3) (b+2) (tailSize b) (internal b (j+2)) := by
  induction j with
  | zero => exact fun _ _ _ he hx hz => level_two he hx hz
  | succ j ih =>
    intro x y z e hx hz
    have hk : 3 ≤ j+3 := by omega
    have hu : z ≤ block b z := grow _ _ _
    have hn : block b x ≤ block b z := iterate_nat_mono (F_mono 3) b hx
    have he := (large_round hk ih).pack (n := block b x) (x := x) e
      (hz.trans hu) hn (hx.trans hu) (hz.trans hu)
    have hN := absorb_count (show 2 ≤ j+3 by omega) hz (block_small hk b z)
    apply le_trans (he.trans (F_mono _ hN))
    exact iterate_nat_le (le_F (j+4)) (show 2 ≤ b+2 by omega) z

theorem internal_bound : InternalBound := by
  intro b
  refine ⟨b+2,tailSize b,fun j x y hj h => ?_⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm] at hk
  subst j
  exact internal_paid b k h (le_max_left _ _) (le_max_right _ _)

theorem elementary_index {i j : ℕ} (h : i ≤ j) (s : ℕ) :
    elementary i s ≤ elementary j s := iter_both le_rfl h (Nat.add_le_add_left h s)

theorem base_round (b : ℕ) :
    Paid 2 (tailSize b) (tailSize b) (round (elementary b) (internal b 1)) := by
  have he := plain_paid (k := 2) le_rfl (show b ≤ tailSize b by unfold tailSize;omega)
  exact he.round he

theorem initial_pack {b k s y : ℕ} {R : Estimate}
    (h : Paid k (tailSize b) (tailSize b) R)
    (e : loops R (elementary b s) (elementary b s) y) :
    y ≤ cutoff (k+1) (tailSize b+2) s := by
  have hm := elementary_index (show b ≤ tailSize b by unfold tailSize;omega) s
  have ht : tailSize b ≤ elementary (tailSize b) s :=
    (Nat.le_add_left _ s).trans (elementary_ge _ _)
  have he := h.pack e ht hm hm ht
  exact he.trans (F_mono _ ((F_mono _ (elementary_step _ _)).trans (elementary_step _ _)))

theorem top_explicit {b i s y : ℕ} (hi : 3 ≤ i) (h : top b i s y) :
    y ≤ cutoff i (tailSize b+2) s := by
  by_cases e : i = 3
  · subst i
    exact initial_pack (base_round b) h
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
    rw [Nat.add_comm] at hj
    subst i
    simp only [top,if_neg e,show j+4-2 = j+2 by omega] at h
    exact initial_pack (large_round (by omega : 3 ≤ j+3) (internal_paid b j)) h

theorem top_bound : TopBound :=
  fun b => ⟨tailSize b+2,fun _ _ _ hi h => top_explicit hi h⟩

end VASS.Budget
