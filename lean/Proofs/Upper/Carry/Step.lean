import Proofs.Upper.Carry.Attach

/-! Carry the old occurrences through the rank-five calculation.
They are left out of the scan family, including when it is empty. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Carry

open Budget Bounds Linear Linear.Ordered Linear.Grouping

theorem step : ∃ c, ∀ {d L n X w : ℕ} {α : Type} {F : α → Journey d}
    {t : Tree d α}, t.Input F 6 L → d ≤ n → w ≤ n → Live F t L X w →
    ∃ Y ≤ (elementary c)^[elementary c n + 1] (n+X),
      t.Answer F L Y ∨ ∃ v < w, Live F t L Y v := by
  classical
  obtain ⟨c,hc⟩ := carry_base
  obtain ⟨z,hz⟩ := task_step
  obtain ⟨⟨v,hv⟩,height⟩ := scan_heights
  obtain ⟨a,ha⟩ := height c 0
  have f := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := (((f.add f).add f).add f).elementary z
  obtain ⟨p,hp⟩ := room_bound a b v
  refine ⟨p,?_⟩
  rintro d L n X w α F t ht hd hw ⟨hl,u,hu,hs,rfl⟩
  let e := entry L
  have he := fits ht.pos hl
  have dx := ht.dim.trans hl
  let j := u.items.get
  let D := {i : Fin u.items.length // (j i).tier ≠ .original}
  let Z : D → ScanTask d := fun i => (j i.val).task e X
  have hJ (i : D) := (hu.good _ (List.get_mem _ i.val)).2 i.property
  have hZ (i : D) : (Z i).Valid X X ∧ dimension (Z i).space ≤ 5 :=
    Job.prepare (hJ i) i.property he le_rfl
  have hD : Fintype.card D ≤ n := (Fintype.card_subtype_le _).trans
    ((Fintype.card_fin _).le.trans ((count_le u e X).trans hw))
  let N := (elementary a)^[elementary v (d+n)] X
  let Q := elementary b N
  have hx : X ≤ N := iterate_nat_le
    (fun x => (Nat.le_add_right x a).trans (elementary_ge a x)) (Nat.zero_le _) X
  have hq : N ≤ Q := (Nat.le_add_right N b).trans (elementary_ge b N)
  have hbnd : room Q ≤ (elementary p)^[elementary p n+1] (n+X) := by
    have hm := iterate_nat_mono (elementary_mono a) (elementary v (d+n))
      (show X ≤ 3*X+3 by omega)
    have h := elementary_mono b hm
    apply le_trans _ (hp d n X hd)
    exact Nat.add_le_add h (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) h)
  by_cases ch : ∃ i : D, (j i.val).Event e X Q
  · obtain ⟨i,change⟩ := ch
    exact ⟨_,hbnd,.inr (update hl hu hs (List.get_mem _ i.val) i.property (hx.trans hq) change)⟩
  have job (i : D) := hz (U := N) (j i.val) e dx he (hJ i) i.property
  rcases ha Z X X _ dx le_rfl (hv _ _ _ hD) (fun i => (hZ i).1) (fun i => (hZ i).2)
    with ⟨i,drop⟩ | ⟨M,hM,hm,_,hN,full⟩
  · have h := (job i).1 drop
    exact (ch ⟨i,h.mono ((elementary_mono z
      (show X+N ≤ N+N+N+N by omega)).trans (hb N))⟩).elim
  have hm' : X ≤ M := (show X ≤ elementary 0 X from elementary_ge 0 X).trans hM
  obtain ⟨Y,hy,B,s,hB,hS,hY,answer⟩ :=
    hc Job.visit u (lower_input ht hu hs hl (hm'.trans hm))
  have hmax : Y ≤ N := hy.trans hN
  refine ⟨Y,hmax.trans (hq.trans ((Nat.le_add_right ..).trans hbnd)),.inl
    (attach hu (hl.trans (hm'.trans (hm.trans hB))) hS hY answer ?_)⟩
  intro x hx' ho
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hx'
  let i : D := ⟨k,ho⟩
  rcases (job i).2 _ _ M N s Y (full i) (hm.trans (hB.trans hS)) hy with h | ok
  · have bd := (elementary_mono z (show X+N+Y+N ≤ N+N+N+N by omega)).trans (hb N)
    exact (ch ⟨i,h.mono bd⟩).elim
  exact ok.more (hm.trans hB)

end VASS.Ordinary.Raw.Terminal.Mixed.Carry
