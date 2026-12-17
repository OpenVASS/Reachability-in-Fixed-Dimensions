import Proofs.Upper.MixedRoute.Release

/-! An arbitrary result of the simultaneous scans now gives either
a concrete local change, or the data for the common terminal call. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget Linear Linear.Ordered Linear.Grouping Bounds

theorem task_step : TaskStep := by
  obtain ⟨a,ha⟩ := last_release
  obtain ⟨c,hc⟩ := five_interval
  have f := elementary_start (id : ℕ → ℕ)
  obtain ⟨z,hz⟩ := (f.elementary a).pair (f.elementary c)
  refine ⟨z,?_⟩
  intro d b L U j e hd he hj ht
  have hw := j.left L
  have hv := j.right L
  have hr : Responsive j.active j.space := Outer.active_responsive _
  have hp := he.2.2.2
  have hb := (Job.prepare hj ht he le_rfl).1.small
  unfold Job.Valid at hj
  cases g : j.tier with
  | original => exact (ht g).elim
  | last =>
    simp only [g] at hj
    obtain ⟨divided,cut⟩ := ha (U := U) j.visit j.space j.active hd hj.1 hj.2.1 hj.2.2 hr
    constructor
    · intro drop
      have ans : Lower j.visit (elementary a (L+U)) := by
        rcases drop with h | ⟨A,hA,ne⟩
        · exact divided h
        exact (cut A _ _ U 0 hw hv hA).1 ne.ne
      exact .inr (.inr (.inr ⟨g,ans.mono (hz _).1⟩))
    rintro X Y M E s K ⟨A,hA,hm,l,T,_,hl,_,hT,hscan⟩ hs hk
    rcases scanned _ _ _ _ _ _ hscan le_rfl hs hk with low | bill | ready
    · have low' : j.Event e L K := .inl ⟨ht,low⟩
      exact .inl (low'.mono (le_trans (by omega) (elementary_ge _ _)))
    · have ans := (cut A _ _ X Y hw hv hA).2 T hm hl hb hT bill
      exact .inl (.inr (.inr (.inr ⟨g,ans.mono (hz _).1⟩)))
    exact .inr ready
  | framed =>
    simp only [g] at hj
    obtain ⟨hu,hs,hh,localCap,kind⟩ := hj
    obtain ⟨divided,cut⟩ := hc (U := U) j.visit j.space j.active hd hp hu hs hh hr
    constructor
    · intro drop
      have ans : Trim j.visit e.cap (elementary c (L+U)) := by
        rcases drop with h | ⟨A,hA,ne⟩
        · exact divided h
        exact (cut A _ _ U 0 hw hv hA).1 ne.ne
      exact .inr (.inr (.inl ⟨g,ans.mono (hz _).2⟩))
    rintro X Y M E s K ⟨A,hA,hm,l,T,hl',hl,_,hT,hscan⟩ hsk hk
    rcases scanned _ _ _ _ _ _ hscan le_rfl hsk hk with low | bill | ready
    · have low' : j.Event e L K := .inl ⟨ht,low⟩
      exact .inl (low'.mono (le_trans (by omega) (elementary_ge _ _)))
    · have ok : Compatible j.visit j.space L e.cap l (j.task e L).component := by
        rcases kind with small | ⟨hf,hpos⟩
        · exact .inl ⟨small,hl'.trans (Nat.succ_le_succ small)⟩
        exact .inr ⟨hf,hpos,localCap,by simp [Job.task,g]⟩
      have ans := (cut A _ _ X Y hw hv hA).2 T hm hl hb ok hT bill
      exact .inl (.inr (.inr (.inl ⟨g,ans.mono (hz _).2⟩)))
    exact .inr ready

end VASS.Ordinary.Raw.Terminal.Mixed
