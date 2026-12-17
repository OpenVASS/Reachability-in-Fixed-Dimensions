import Proofs.Upper.WindowPass.Batch

/-! A solution for each individual window yields the simultaneous
scans at the scale required for the next pair of ranks. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d n L U X N a b c g p q r k m : ℕ} {top : Bool} {I : Type} [Fintype I]
    {P : Journey d → Prop} {e : Entry} {j : Job d} {J : I → Job d}
    {R : ℕ → ℕ} {A : Middle d}

theorem window_pass : WindowPass := by
  intro b c g
  obtain ⟨a,ha⟩ := carry_allowance (b+c)
  obtain ⟨v,hv⟩ := step_price a g
  refine ⟨v,?_⟩
  intro top r k hk windows I fi d z L n P e J mode hd hn he hc hi ho hj
  let h := elementary g n + 1
  have pos : 1 ≤ h := Nat.succ_pos _
  let m := steps d (Fintype.card I) h
  let R (i : ℕ) := (F k)^[a*h*i] (L+a)
  let U := R m + L
  have hx (i) : L+a ≤ R i := grow ..
  have hL (i) : L ≤ R i := (Nat.le_add_right ..).trans (hx i)
  have allowance (i) := ha L k h (R i) hk pos (hL i) ((Nat.le_add_left ..).trans (hx i))
  have next (i) : R (i+1) = (F k)^[a*h] (R i) := by
    unfold R
    rw [Nat.mul_succ,Nat.add_comm _ (a*h),iterate_add_apply]
  have hR : StrictMono R := strictMono_nat_of_lt_succ fun i =>
    (allowance i).1.trans_eq (next i).symm
  have gap (i) : elementary b (L+R i) < R (i+1) := by
    obtain ⟨M,_,hs,ht⟩ := (allowance i).2.2
    have hM : M < twoCalls k M := (F_ge k M).trans (le_F k _)
    exact ((selectionCost.pad hk pos (Nat.le_add_right ..)).trans hs).trans_lt
      (hM.trans_le (ht.trans (next i).ge))
  have hN : R (m+1) ≤ scanPrice v k n L := hv d _ n k L hn hi
  have hE : selectionCost c k h (L+U+U) ≤ R (m+1) :=
    (selectionCost.mono (Nat.le_add_left c b) le_rfl le_rfl le_rfl).trans
      ((allowance m).2.1.trans (next m).ge)
  have hU : U ≤ R (m+1) := by
    have := selectionCost.ge c k h (L+U+U)
    omega
  rcases batch windows mode hd hn he hc ho hj hk hR (hL 0) gap
    with ⟨i,low⟩ | ⟨i,drop⟩ | ⟨x,lt,scan⟩
  · exact .inl ⟨i,low.mono (hU.trans hN)⟩
  · exact .inr (.inl ⟨i,drop.enlarge (hU.trans hN)⟩)
  obtain ⟨M,hm,hs,ht⟩ := (allowance x).2.2
  have hs' := (selectionCost.mono (Nat.le_add_left c b) le_rfl le_rfl le_rfl).trans hs
  have hy := ht.trans (next x).ge
  have hm' := hy.trans (hR.monotone (Nat.succ_le_succ lt.le))
  apply Or.inr
  apply ScanResult.mono _ hN
  exact .inr ⟨M,(hL x).trans hm,hm',fun i =>
    ((scan i).relax hm hy hs' hE).enlarge hU⟩

theorem paired_scans_of_windows (h : PairedWindows) : PairedScans := by
  obtain ⟨b,c,g,h⟩ := h
  obtain ⟨a,ha⟩ := window_pass b c g
  refine ⟨a,?_⟩
  intro k hk
  have hk' : 2 ≤ k := by omega
  exact ⟨ha _ _ k hk' (h k hk).1,ha _ _ k hk' (h k hk).2⟩

theorem paired_windows (h : PairedWindows) :
    EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex :=
  paired_conclusion (paired_scans_of_windows h)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
