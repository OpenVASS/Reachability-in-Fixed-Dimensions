import Statements.MixedRank

/-! Preserve adjacency at each join and retain projection at arbitrary stocks. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

variable {d r L K : ℕ} {α : Type} {F : α → Journey d} {Good : α → Prop}
  {s v : Chain d} {t u : Tree d α} {W : Journey d}

theorem LiftAt.low (hs : Chain.Ready K s) (he : Chain.above r s = 0) :
    LiftAt F Good r K s (.low s) :=
  ⟨⟨hs,he⟩,rfl,rfl,fun _ _ _ h => h,fun _ h => False.elim (List.not_mem_nil h)⟩

theorem LiftAt.high {a : α} (h : Good a) :
    LiftAt F Good r K (.visit (F a)) (.high a) := by
  refine ⟨True.intro,rfl,rfl,fun _ _ _ e => e,?_⟩
  intro b hb
  obtain rfl := List.mem_singleton.mp hb
  exact h

theorem LiftAt.join (ht : LiftAt F Good r K s t) (hu : LiftAt F Good r K v u) (he : s.last = v.first) :
    LiftAt F Good r K (s.join v) (t.join u) := by
  have hz := ht.last.trans (he.trans hu.first.symm)
  refine ⟨⟨hz,ht.valid,hu.valid⟩,ht.first,hu.last,?_,?_⟩
  · rintro x y k ⟨z,i,j,hi,hj,hij⟩
    exact ⟨z,i,j,ht.project _ _ _ hi,hu.project _ _ _ hj,hij⟩
  · intro a ha
    rw [items] at ha
    exact (List.mem_append.mp ha).elim (ht.good a) (hu.good a)

theorem LiftAt.visit (ht : LiftAt F Good r K s t) (hp : s.Represents W.graph W.start W.finish) :
    LiftAt F Good r K (.visit W) t :=
  ⟨ht.valid,ht.first.trans hp.first,ht.last.trans hp.last,
    fun x y k h => hp.project _ _ _ (ht.project x y k h),ht.good⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
