import Proofs.Upper.SplitVisit.Support

namespace VASS.Ordinary

variable {d p q L M i : ℕ} {G H w u v : List (Arc d)} {x y z : Config d} {a e : Arc d}
    {J K : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

namespace Raw.Chain

open Journey

variable {s r : Chain d}

theorem singleton (h : Slot G J) (hs : J.graph ⊆ J.word)
    (hl : G.length ≤ L) (hv : BoundUpdates G L) :
    Ready L (visit J) ∧ (visit J).Represents G J.start J.finish := by
  refine ⟨⟨h.length_le.trans hl,fun a ha => hv a (h.sub ha),h.strong,h.run,hs⟩,
    rfl,rfl,?_,?_⟩
  · intro k hk
    rw [above,if_neg (not_le.mpr ((cycleRank_mono h.sub).trans_lt hk))]
  · rintro _ _ _ ⟨u,hu,he⟩
    exact ⟨u,hu.mono h.sub,he⟩

theorem jump (hf : a.Fires x y) (ha : a ∈ G) (hv : BoundUpdates G L) :
    Ready L (bridge x.stock y.stock) ∧
    (bridge x.stock y.stock).Represents G x y := by
  refine ⟨?_,rfl,rfl,fun _ _ => rfl,?_⟩
  · intro i
    rw [hf.2.2,add_comm,add_sub_cancel_right]
    exact hv a ha i
  · intro b c k h
    refine ⟨[a],.single ha ⟨hf.1,hf.2.1,fun i => ?_⟩,h.1⟩
    have := h.2 i
    have := hf.2.2 i
    change (c i : ℤ) = b i + a.change i
    omega

theorem bind (h : s.Represents G x y) (g : r.Represents G y z) :
    (s.join r).Represents G x z := by
  refine ⟨h.first,g.last,fun i hi => ?_,?_⟩
  · rw [above,h.rank _ hi,g.rank _ hi]
  · rintro a b k ⟨c,m,n,hm,hn,hk⟩
    obtain ⟨u,hu,he⟩ := h.project _ _ _ hm
    obtain ⟨v,hv,hv'⟩ := g.project _ _ _ hn
    exact ⟨_,hu.append hv,by rw [List.length_append];omega⟩

theorem compose (h : Ready L s ∧ s.Represents G x y) (g : Ready L r ∧ r.Represents G y z) :
    Ready L (s.join r) ∧ (s.join r).Represents G x z :=
  ⟨⟨h.2.last.trans g.2.first.symm,h.1,g.1⟩,bind h.2 g.2⟩

theorem Represents.enlarge (h : s.Represents H x y) (hs : H ⊆ G) :
    s.Represents G x y := by
  refine ⟨h.first,h.last,fun i hi => h.rank i ((cycleRank_mono hs).trans_lt hi),?_⟩
  intro a b k he
  obtain ⟨u,hu,hl⟩ := h.project _ _ _ he
  exact ⟨u,hu.mono hs,hl⟩

end Raw.Chain
end VASS.Ordinary
