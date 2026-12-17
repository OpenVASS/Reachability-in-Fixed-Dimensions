import Proofs.Upper.NestedWindows.Heights

/-! Spend one window and leave a square allowance at the next
index. The same uniform threshold works all the way down. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d r j k c f g L M U h p q z a b t s x y l i n N K B : ℕ}
    {P Q W : ℕ → ℕ → Prop} {R : ℕ → ℕ}

namespace NestedWindows

theorem descend (b c : ℕ) :
    ∃ t, ∀ {d r k L : ℕ} {P : ℕ → ℕ → Prop},
      2 ≤ r → d ≤ L → k ≤ L*L → t ≤ L → Stable P →
      NestedWindows d c r k L (twoCalls (r+1) L) P →
      ∃ M, L ≤ M ∧ twoCalls r M ≤ twoCalls (r+1) L ∧
        elementary b M ≤ twoCalls (r+1) L ∧
        NestedWindows d c (r-1) (M*M) M (twoCalls r M) P ∧
        NestedWindows d c (r-1) (M*M) M (elementary b M) P := by
  obtain ⟨a,hstep⟩ := heights_step b c
  obtain ⟨t,hsize⟩ := heights_size a
  refine ⟨t,?_⟩
  intro d r k L P hr hd hk ht hs hw
  let R := heights a r L
  obtain ⟨hR,hgap⟩ := hstep r L hr
  have hq := hsize d r k L hr hd hk ht
  obtain ⟨i,j,⟨_,hj,hi⟩,hn⟩ := (step hr).mp hw R 0 (Scan.width d k) 0 hR.monotone hq
    (by simp)
  have hij : i+1 ≤ j := (Nat.add_le_add_left (Scan.width_pos d 0) _).trans hi
  have he : R j ≤ twoCalls (r+1) L := (hR.monotone hj).trans hq
  let M := selectionCost c r 1 (L+R i)
  obtain ⟨hm,h₁,h₂⟩ := hgap i
  have h₁' : elementary b M ≤ R j := h₁.trans (hR.monotone hij)
  have h₂' : twoCalls r M ≤ R j := h₂.trans (hR.monotone hij)
  have hk' : k*M ≤ M*M := Nat.mul_le_mul_right _ (hk.trans ((Nat.le_add_left ..).trans hm))
  exact ⟨M,(Nat.le_add_right ..).trans hm,h₂'.trans he,h₁'.trans he,
    hn.relax hs le_rfl hk' le_rfl h₂',hn.relax hs le_rfl hk' le_rfl h₁'⟩

end NestedWindows

theorem realize_windows : RealizeWindows := by
  intro b c
  obtain ⟨t,h⟩ := NestedWindows.descend b c
  refine ⟨t,?_⟩
  intro d r k L P hr hd hk ht hs hw
  induction r using Nat.strong_induction_on generalizing k L with
  | h r ih =>
    obtain ⟨M,hm,h₂,h₁,hnext,hend⟩ := h hr hd hk ht hs hw
    by_cases he : r = 2
    · subst r
      exact ⟨M,hm,h₁,NestedWindows.one.mp hend⟩
    obtain ⟨N,hN,hE,hP⟩ := ih (r-1) (by omega) (by omega)
      (hd.trans hm) le_rfl (ht.trans hm)
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]; exact hnext)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hE
    exact ⟨N,hm.trans hN,hE.trans h₂,hP⟩

end VASS.Ordinary.Raw.Terminal
