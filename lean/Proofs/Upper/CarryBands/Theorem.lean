import Statements.CarryBands
import Proofs.Upper.SelectionBands.Theorem

/-! Extend each height step by two iterations of the same function.
These pay for a lower answer after the site budget has been fixed. -/

namespace VASS.Ordinary.Raw.Terminal

open Budget Function ScanTask

theorem carry_allowance (b : ℕ) :
    ∃ a, ∀ X j k Y, 2 ≤ j → 1 ≤ k → X ≤ Y → a ≤ Y →
      let T := (F j)^[a*k] Y
      Y < T ∧ selectionCost b j k (X+(Y+X)+(Y+X)) ≤ T ∧
      ∃ M, Y ≤ M ∧ selectionCost b j k (X+Y) ≤ M ∧ twoCalls j M ≤ T := by
  obtain ⟨a,ha⟩ := allowance_step b 0 0
  refine ⟨a+2,?_⟩
  intro X j k Y hj hk hx hy T
  obtain ⟨hp,he,M,hm,_,hs,h₀⟩ := ha X j k Y hj hk hx (by omega)
  have ht : (F j)^[a*k] Y ≤ T := iterate_nat_le (le_F _) (Nat.mul_le_mul_right _ (by omega)) _
  have hM : M ≤ (F j)^[a*k] Y :=
    (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans h₀)
  refine ⟨hp.trans_le ht,he.trans ht,M,hm,hs,?_⟩
  apply (iterate_nat_mono (F_mono j) 2 hM).trans
  rw [← iterate_add_apply]
  apply iterate_nat_le (le_F _)
  rw [Nat.add_mul]
  omega

theorem carry_bands : CarryBands := by
  obtain ⟨b,hb⟩ := ScanTask.batch
  obtain ⟨a,ha⟩ := carry_allowance b
  refine ⟨a,?_⟩
  intro I fi d Z X n j k hd hn hj hk hv hZ
  let R (i : ℕ) := (F j)^[a*k*i] (X+a)
  let m := batchLength d (Fintype.card I)
  let U := R m + X
  have hx (i) : X+a ≤ R i := grow ..
  have hX (i) : X ≤ R i := (Nat.le_add_right ..).trans (hx i)
  have h (i) := ha X j k (R i) hj hk (hX i) ((Nat.le_add_left ..).trans (hx i))
  have next (i) : R (i+1) = (F j)^[a*k] (R i) := by
    unfold R
    rw [Nat.mul_succ,Nat.add_comm _ (a*k),iterate_add_apply]
  have hR : StrictMono R := strictMono_nat_of_lt_succ fun i => (h i).1.trans_eq (next i).symm
  have hE : selectionCost b j k (X+U+U) ≤ R n :=
    (h m).2.1.trans ((next m).ge.trans (hR.monotone hn))
  have hU : U ≤ R n := by
    have := selectionCost.ge b j k (X+U+U)
    omega
  rcases hb Z X j k R hd hR hj hk (fun i => (hv i).enlarge (hX 0)) hZ
    with ⟨i,drop⟩ | ⟨x,hx',offer⟩
  · exact .inl ⟨i,drop.enlarge hU⟩
  obtain ⟨M,hm,hs,ht⟩ := (h x).2.2
  have hk' := ht.trans (next x).ge
  have hN := hk'.trans (hR.monotone (Nat.le_trans hx' (Nat.le_of_succ_le hn)))
  exact .inr ⟨M,(hX x).trans hm,hN,fun i =>
    ((offer i).relax hm hk' hs hE).enlarge hU⟩

end VASS.Ordinary.Raw.Terminal
