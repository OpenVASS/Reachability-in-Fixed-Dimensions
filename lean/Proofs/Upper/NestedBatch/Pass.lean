import Proofs.Upper.NestedBatch.Join

/-! Every live batch descends once. Its error budget and the number
of iterations are fixed before the choice of the successful window. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Bounds Function Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d n L U X N a b c f g p q r k m h z t Y M : ℕ} {top : Bool} {I : Type} [Fintype I]
    {P : Journey d → Prop} {e : Entry} {j : Job d} {J : I → Job d}
    {R : ℕ → ℕ} {A : Middle d} {Z : ScanTask d} {Q : ℕ → ℕ → Prop}

theorem nested_pass (b c g f w : ℕ) (hcf : c ≤ f) :
    ∃ a, ∀ top r k, 2 ≤ k → NestedScan top r k b c g → NestedPaced top r k a f w := by
  let u := b+f
  obtain ⟨a,ha⟩ := joint_allowance u w
  obtain ⟨v,hv⟩ := joint_price a g
  refine ⟨v,?_⟩
  intro top r k hk windows I fi d l L n z P e J Q mode hd hn he hc hi ho hj N hs hz hQ
  let h := elementary g n + 1
  have pos : 1 ≤ h := Nat.succ_pos _
  let m := jointSteps d (Fintype.card I) h z
  let R (i : ℕ) := (F k)^[a*h*i] (n+L+a)
  let U := R m + L
  have hx (i) : n+L+a ≤ R i := grow ..
  have hL (i) : L ≤ R i := by have := hx i;omega
  have allowance (i) := ha L k h (R i) hk pos (hL i) ((Nat.le_add_left ..).trans (hx i))
  have next (i) : R (i+1) = (F k)^[a*h] (R i) := by
    unfold R
    rw [Nat.mul_succ,Nat.add_comm _ (a*h),iterate_add_apply]
  have hR : StrictMono R := strictMono_nat_of_lt_succ fun i =>
    (allowance i).1.trans_eq (next i).symm
  have gap (i) : elementary b (L+R i) < R (i+1) := by
    obtain ⟨M,hm,_,ht⟩ := (allowance i).2.2
    have hM : M < twoCalls k M := (F_ge k M).trans (le_F k _)
    exact ((selectionCost.pad hk pos (Nat.le_add_right ..)).trans hm).trans_lt
      (hM.trans_le ((le_max_right ..).trans (ht.trans (next i).ge)))
  have hN : R (m+1) ≤ N := hv d _ n k L z hn hi hz
  have hE : selectionCost c k h (L+U+U) ≤ N :=
    (selectionCost.mono (show c ≤ u by unfold u; omega) le_rfl le_rfl le_rfl).trans
      ((allowance m).2.1.trans ((next m).ge.trans hN))
  have hU : U ≤ N := by
    have := selectionCost.ge c k h (L+U+U)
    omega
  rcases gather_jobs windows mode hd hn he hc ho hj hk hR (hL 0) gap hs hQ
      ((Nat.le_add_right ..).trans hU) with ⟨i,low⟩ | ⟨i,drop⟩ | ⟨x,lt,jobs,earlier⟩
  · exact .inl ⟨i,low.mono hU⟩
  · exact .inr (.inl ⟨i,drop.enlarge hU⟩)
  obtain ⟨M,hm,hm',ht⟩ := (allowance x).2.2
  have hy := ht.trans (next x).ge
  have hp : R x ≤ selectionCost u k h (L+R x) :=
    (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (selectionCost.ge ..))
  have hn' := (show n ≤ R x by have := hx x;omega).trans hp
  exact .inr (.inr ⟨M,(hL x).trans (hp.trans hm),hy.trans ((hR.monotone
    (Nat.succ_le_succ lt.le)).trans hN),join_calls hs hU hE hcf hy hm hm' (hi.trans hn')
      (hz.trans (Nat.mul_le_mul hn' hn'))
      (selectionCost.mono (by unfold u;omega) le_rfl le_rfl le_rfl)
      (selectionCost.mono (Nat.le_add_left ..) le_rfl pos le_rfl) jobs earlier⟩)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
