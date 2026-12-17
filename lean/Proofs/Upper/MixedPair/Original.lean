import Proofs.Upper.MixedPair.Event

/-! After a full-rank store keep the whole interval as one child. Its rank lies below the original rank. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping Bounds

variable {d r b L K N P M U l n : ℕ} {F : Journey d} {H : Space d} {s : Chain d}
  {e : Entry} {j : Job d} {R : Journey d → Prop}

theorem original_event {X : ℕ} (hd : d = r+2) (hr : cycleRank j.visit.graph = d)
    (he : e.Fits N) (ht : j.tier = .original) (hp : 0 < N)
    (h : Head.Into j.visit e.initial N) : Event r b R e X N j := by
  obtain ⟨Z,H,t,hz,hf,kind,_⟩ := h
  let a : Job d := ⟨Z,H,t⟩
  have ha : Valid r b R e N a ∧ a.tier ≠ .original ∧ dimension H < d := by
    rcases kind with ⟨rfl,hh,hg,hb⟩ | ⟨rfl,hh⟩
    · have hc := he.2.2.1
      have hl : LocalBound Z e.cap := ⟨fun _ h i => (hb.1 _ h i).trans hc,
        fun G hs W hw => (hb.2 G hs W hw).trans hc⟩
      refine ⟨?_,by simp [a],by omega⟩
      exact ⟨hf.used,hf.space,show dimension H = r+1 by omega,hl,.inr ⟨hf,hg⟩⟩
    refine ⟨?_,by simp [a],by omega⟩
    exact ⟨hf.used,hf.space,show dimension H = r by omega,.inl hf⟩
  refine .inr ⟨.high a,True.intro,⟨hz.first,hz.last,?_,hz.project⟩,hp,?_,?_⟩
  · intro i hi
    have hlt : cycleRank Z.graph < i :=
      (dim_le hf.space).trans_lt (ha.2.2.trans (hr ▸ hi))
    change Chain.above i (.visit Z) = 0
    rw [Chain.above,if_neg hlt.not_ge]
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ha.1
  · rw [ht,Pending.children]
    exact ⟨le_rfl,fun p h => (List.mem_singleton.mp h).symm ▸ ha.2.1⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
