import Statements.PlaneBatch
import Proofs.Upper.PlaneHead.Label
import Proofs.Upper.NestedCarry.Induction

/-! A top-level step needs no inherited test. Once the common scan
returns, each original either supplies its proposal or gives a
strict reduction of the pending weight. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Plane

open Budget Linear Linear.Ordered Linear.Grouping Pair

variable {d r b L X Q M Y K : ℕ} {s : Chain d} {e : Entry} {u : Tree d (Job d)}

theorem finish (hp : 0 < L) (hl : L ≤ X) (he : e.Fits X)
    (hu : Tree.LiftAt Job.visit (Good true r b (PendingOffer r b e) e X) r X s u)
    (hx : X ≤ M) (hm : M ≤ Y) (hy : Y ≤ K)
    (hq : X ≤ Q) (hb : elementary b (e.initial+K) ≤ Q)
    (solve : (∀ i ∈ u.items, Provides i.visit M Y K) → (u.body Job.visit).Closed K)
    (new : ∀ i ∈ u.items, i.tier ≠ .original → Provides i.visit M Y K)
    (same : ¬∃ i ∈ u.items, Event r b (PendingOffer r b e) e X Q i) : s.Closed K := by
  have h : (u.body Job.visit).Closed K := by
    apply solve
    intro i hi
    by_cases ho : i.tier = .original
    · have hv := (hu.good i hi).1
      simp only [Valid,ho] at hv
      have test := he.2.1.trans (he.2.2.2.trans (hx.trans hm))
      have hp' := hp.trans_le (hl.trans hq)
      rcases hv with ⟨hd,hr,old⟩ | ⟨hr,old⟩
      · rcases old M Y K test hy with drop | yes
        · exact (same ⟨i,hi,original_event hd hr (he.mono hq) ho hp' (drop.mono hb)⟩).elim
        exact yes
      rcases old M Y K test hy with drop | yes
      · exact (same ⟨i,hi,event hr (he.mono hq) ho hp' (drop.mono hb)⟩).elim
      exact yes
    exact new i hi ho
  have exec := hu.project _ _ _ h
  rw [hu.first,hu.last] at exec
  exact exec

theorem step (a b : ℕ) :
    ∃ c, ∀ {d r k t L n X w f v : ℕ} {s : Chain d} {e : Entry},
      2 ≤ k → Paced r k a f v → NestedCarry r k t f v →
      0 < L → d ≤ L → Bounded L s.first → Bounded L s.last →
      d ≤ n → e.cap ≤ n → w ≤ n → Live true r b t L (PendingOffer r b e) s e X w →
      ∃ Y ≤ scanPrice c k n X, s.Closed Y ∨ ∃ v < w, Live true r b t L (PendingOffer r b e) s e Y v := by
  classical
  obtain ⟨z,hz⟩ := Pair.task_step
  have f := elementary_start (id : ℕ → ℕ)
  obtain ⟨q,hq⟩ := ((f.add f).elementary b).pair ((((f.add f).add f).add f).elementary z)
  obtain ⟨p,hp⟩ := (f.elementary q).add (f.elementary q)
  obtain ⟨c,hc⟩ := scanPrice.after a p
  refine ⟨c,?_⟩
  rintro d r k t L n X w f v s e hk scan lower pos dim first last hd he' hw
    ⟨hl,ht,he,u,hu,hs,rfl⟩
  let P := PendingOffer (d := d) r b e
  have hstable : Stable (fun _ _ => True) := fun _ _ _ => trivial
  have dx := dim.trans hl
  let J := u.items.get
  let I := {i : Fin u.items.length // (J i).tier ≠ .original}
  have valid (i : I) := hu.good (J i.val) (List.get_mem _ i.val)
  have count : Fintype.card I ≤ n := (Fintype.card_subtype_le _).trans
    ((Fintype.card_fin _).le.trans ((count_le u e X).trans hw))
  let N := scanPrice a k n X
  let Q := elementary q N
  have hx : X ≤ N := (Nat.le_add_left ..).trans (scanPrice.ge ..)
  have hQ : N ≤ Q := (Nat.le_add_right N q).trans (elementary_ge q N)
  have maxQ : Q+Q ≤ scanPrice c k n X := (hp N).trans (hc k n X hk)
  have cost : N ≤ scanPrice c k n X := hQ.trans ((Nat.le_add_right ..).trans maxQ)
  by_cases ch : ∃ i ∈ u.items, Event r b P e X Q i
  · obtain ⟨i,hi,ev⟩ := ch
    exact ⟨_,maxQ,.inr (change hl ht he hu hs hi (by simp) (hx.trans hQ) ev)⟩
  have job (i : I) := hz (U := N) P (J i.val) e dx he (valid i).1 i.property
  rcases scan P e (fun i : I => J i.val) _ dx hd he he' count (fun i => i.property)
      valid hstable (Nat.zero_le _) (NestedWindows.fixed hstable trivial)
    with ⟨i,low⟩ | ⟨i,drop⟩ | ⟨M,hM,hN,calls⟩
  · have ev : Event r b P e X N (J i.val) := .inl ⟨i.property,low⟩
    exact (ch ⟨_,List.get_mem _ i.val,ev.mono hQ⟩).elim
  · have h := (job i).1 drop
    have lim := (elementary_mono z (show X+N ≤ N+N+N+N by omega)).trans (hq N).2
    exact (ch ⟨_,List.get_mem _ i.val,h.mono lim⟩).elim
  have heq := max_eq_left (ht.trans hM)
  obtain ⟨K,hK,B,Y,hB,hY,hy,⟨_,full⟩,solve⟩ :=
    lower Job.visit u _ (lower_input pos dim first last hu hs hl hM)
      (joint_stable hstable) (by rw [heq];exact calls)
  change K ≤ childLimit v k (max M t) at hK
  rw [heq] at hK
  have hkn : K ≤ N := hK.trans hN
  have hinit := he.1.trans (he.2.2.2.trans hx)
  have hb := (elementary_mono b (Nat.add_le_add hinit hkn)).trans (hq N).1
  refine ⟨K,hkn.trans cost,.inl
    (finish pos hl he hu (hM.trans hB) hY hy (hx.trans hQ) hb solve ?_ ch)⟩
  intro i hi ho
  obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hi
  let g : I := ⟨l,ho⟩
  rcases (job g).2 _ _ B N Y K (full g) hY le_rfl with ev | offer
  · have lim := (elementary_mono z (show X+N+K+N ≤ N+N+N+N by omega)).trans (hq N).2
    exact (ch ⟨_,List.get_mem _ l,ev.mono lim⟩).elim
  exact offer

end VASS.Ordinary.Raw.Terminal.Mixed.Plane
