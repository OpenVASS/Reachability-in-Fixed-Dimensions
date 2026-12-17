import Statements.MixedRound
import Proofs.Upper.MixedRoute.Step
import Proofs.Upper.ScanHeights.Theorem

/-! One round on an arbitrary mixture. Only non-original visits
participate in the simultaneous scans. Every original can react to
the same terminal height, even when there are no scans. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget Bounds Linear Linear.Ordered Linear.Grouping

theorem round_step : RoundStep := by
  classical
  intro b
  obtain ⟨c,hc⟩ := common_call
  obtain ⟨z,hz⟩ := task_step
  obtain ⟨⟨v,hv⟩,height⟩ := scan_heights
  obtain ⟨a,ha⟩ := height c 0
  have f := elementary_start (id : ℕ → ℕ)
  obtain ⟨u,hu⟩ := ((f.add f).elementary b).pair ((((f.add f).add f).add f).elementary z)
  refine ⟨a,u,v,?_⟩
  intro d h r L I fi A F j e hg hr he hs hj N Q
  let D := {i : Fin h // (j i).tier ≠ .original}
  let Z : D → ScanTask d := fun i => (j i.val).task e L
  have ht (i : D) : (Z i).Valid L L ∧ dimension (Z i).space ≤ 5 :=
    Job.prepare (hj i.val) i.property he le_rfl
  have hD : Fintype.card D ≤ r :=
    (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans hr)
  have hl : L ≤ N :=
    iterate_nat_le (fun x => (Nat.le_add_right x a).trans (elementary_ge a x))
      (Nat.zero_le _) L
  have hq : N ≤ Q := (Nat.le_add_right N u).trans (elementary_ge u N)
  refine ⟨hl.trans hq,?_⟩
  have hJ := fun i h => hz (U := N) (j i) e hg.dim he (hj i) h
  rcases ha Z L L _ hg.dim le_rfl (hv _ _ _ hD) (fun i => (ht i).1)
    (fun i => (ht i).2) with ⟨i,drop⟩ | ⟨M,hM,hm,hk,hN,full⟩
  · have step := (hJ i.val i.property).1 drop
    exact .inr ⟨i.val,step.mono ((elementary_mono z
      (show L+N ≤ N+N+N+N by omega)).trans (hu N).2)⟩
  let s := size L M
  let K := elementary c s
  have hK : K ≤ N := hN
  by_cases changed : ∃ i, (j i).Event e L Q
  · exact .inr changed
  left
  apply Chain.Exec.weaken _ (hK.trans hq)
  apply hc A F L M hg
  intro i
  rw [hs i]
  by_cases ho : (j i).tier = .original
  · have h := hj i
    simp only [Job.Valid,ho] at h
    have htest := he.2.1.trans (he.2.2.2.trans
      ((show L ≤ elementary 0 L from elementary_ge 0 L).trans (hM.trans hm)))
    rcases h M s K htest hk with ch | ready
    · have hp := he.1.trans (he.2.2.2.trans hl)
      have bd := (elementary_mono b (Nat.add_le_add hp hK)).trans (hu N).1
      exact (changed ⟨i,.inr (.inl ⟨ho,ch.mono bd⟩)⟩).elim
    exact ready
  rcases (hJ i ho).2 M K M N s K (full ⟨i,ho⟩) hm le_rfl with ch | ready
  · have bd := (elementary_mono z (show L+N+K+N ≤ N+N+N+N by omega)).trans (hu N).2
    exact (changed ⟨i,ch.mono bd⟩).elim
  exact ready

end VASS.Ordinary.Raw.Terminal.Mixed
