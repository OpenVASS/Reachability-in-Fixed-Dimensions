import Proofs.Upper.MixedPair.Interval
import Proofs.Upper.MixedPair.Last
import Proofs.Upper.MixedPair.Original

/-! A specified scan either revokes a mark, replaces its parent, or supplies a proposal for the common call. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping Bounds

variable {d r b L K N P M U l n : ℕ} {F : Journey d} {H : Space d} {s : Chain d}
  {e : Entry} {j : Job d} {R : Journey d → Prop}

theorem release_size (a c : ℕ) : ∃ z, ∀ x,
    elementary a x ≤ elementary z x ∧ elementary c x ≤ elementary z x ∧
    elementary c x*(2*elementary c x+1) ≤ elementary z x := by
  have f := elementary_start (id : ℕ → ℕ)
  have h := f.elementary c
  obtain ⟨z,hz⟩ := ((f.elementary a).add h).add (h.mul (((Within.const 2).mul h).add (.const 1)))
  refine ⟨z,?_⟩
  intro x
  have hx : elementary a x + elementary c x + elementary c x*(2*elementary c x+1) ≤
      elementary z x := hz x
  omega

theorem task_step : TaskStep := by
  obtain ⟨a,ha⟩ := release_last
  obtain ⟨c,hc⟩ := release_upper
  obtain ⟨z,hz⟩ := release_size a c
  refine ⟨z,?_⟩
  intro d r b L U P j e hd he hj ht
  have hw := j.left L
  have hv := j.right L
  have hr : Responsive j.active j.space := Outer.active_responsive _
  have hp := he.2.2.2
  have hb := (hj.prepare ht he le_rfl).1.small
  unfold Valid at hj
  cases g : j.tier with
  | original => exact (ht g).elim
  | last =>
    simp only [g] at hj
    obtain ⟨divided,cut⟩ := ha (U := U) j.visit j.space j.active hd hj.1 hj.2.1 hj.2.2.1 hr
    constructor
    · intro drop
      have ans : LowerAt r j.visit (elementary a (L+U)) := by
        rcases drop with h | ⟨A,hA,ne⟩
        · exact divided h
        exact (cut A _ _ U 0 hw hv hA).1 ne.ne
      exact lower_event g (ans.mono (hz _).1)
    rintro X Y M E s K ⟨A,hA,hm,l,T,_,hl,_,hT,hscan⟩ hs hk
    rcases scanned _ _ _ _ _ _ hscan le_rfl hs hk with low | bill | ready
    · have low' : Event r b P e L K j := .inl ⟨ht,low⟩
      exact .inl (low'.mono (le_trans (by omega) (elementary_ge _ _)))
    · have ans := (cut A _ _ X Y hw hv hA).2 T hm hl hb hT bill
      exact .inl (lower_event g (ans.mono (hz _).1))
    exact .inr ready
  | framed =>
    simp only [g] at hj
    obtain ⟨hu,hs,hh,localCap,kind⟩ := hj
    obtain ⟨divided,cut⟩ := hc (U := U) j.visit j.space j.active hd hp hu hs hh hr localCap kind
    constructor
    · intro drop
      have ans : TrimAt r j.visit e.cap (elementary c (L+U)) := by
        rcases drop with h | ⟨A,hA,ne⟩
        · exact divided h
        exact (cut A _ _ U 0 hw hv hA).1 ne.ne
      exact trim_event g ans (hz _).2.1 (hz _).2.2
    rintro X Y M E s K ⟨A,hA,hm,l,T,hl',hl,_,hT,hscan⟩ hsk hk
    rcases scanned _ _ _ _ _ _ hscan le_rfl hsk hk with low | bill | ready
    · have low' : Event r b P e L K j := .inl ⟨ht,low⟩
      exact .inl (low'.mono (le_trans (by omega) (elementary_ge _ _)))
    · have ht' : T.Realizes j.visit.graph A.first A.middle A.last j.space e.cap := by
        simpa only [Job.task,g,if_true] using hT
      have ans := (cut A _ _ X Y hw hv hA).2 T hm hl hl' ht' bill
      exact .inl (trim_event g ans (hz _).2.1 (hz _).2.2)
    exact .inr ready

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
