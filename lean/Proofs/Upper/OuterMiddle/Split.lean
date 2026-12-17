import Statements.OuterMiddle
import Proofs.Upper.OuterGroups.Blocks
import Proofs.Upper.SplitVisit.Theorem

/-! Split only after the rank drop. Each input piece gives at most
twice the current graph bound plus one leaves. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Chain Linear Linear.Ordered Linear.Grouping

variable {d l r L P M R E B U K X Y q n b : ℕ} {F Z : Journey d}
  {A : Middle d} {T : Track d l} {I : Panel d l r} {H : Space d}
  {G w u v : List (Arc d)} {x y z : Config d} {f : Row d}
  {C : Finset (Stock d)} {S : Finset (Fin l)} {J V W : Finset (Fin d)}
  {s t : Chain d} {g : Fin l → Row d} {ρ : Fin l → Journey.Representatives d}

theorem OrdinaryPart.join (h : OrdinaryPart G x y r K n) (g : OrdinaryPart G y z r K b) :
    OrdinaryPart G x z r K (n+b) := by
  obtain ⟨s,hs,hr,he,hn⟩ := h
  obtain ⟨t,ht,hq,hf,hb⟩ := g
  obtain ⟨hu,hv⟩ := Chain.compose (s := s) (r := t) ⟨hs,hr⟩ ⟨ht,hq⟩
  refine ⟨_,hu,hv,?_,?_⟩
  · rw [above,he,hf,zero_add]
  · rw [Chain.size,Nat.add_mul]
    exact Nat.add_le_add hn hb

theorem OrdinaryPart.more (h : OrdinaryPart G x y r K n) (hn : n ≤ b) :
    OrdinaryPart G x y r K b := by
  obtain ⟨s,hs,hr,he,hc⟩ := h
  exact ⟨s,hs,hr,he,hc.trans (Nat.mul_le_mul_right _ hn)⟩

theorem ordinary_visit (h : Run Z.graph Z.start Z.word Z.finish)
    (hl : Z.graph.length ≤ K) (hu : BoundUpdates Z.graph K)
    (hd : cycleRank Z.graph < r) (hp : (Chain.visit Z).Represents G x y) :
    OrdinaryPart G x y r K 1 := by
  obtain ⟨s,hs,hr,hn⟩ := split_visit _ _ _ _ _ h hl hu
  refine ⟨s,hs,⟨hr.first.trans hp.first,hr.last.trans hp.last,?_,?_⟩,hr.rank _ hd,?_⟩
  · intro i hi
    have hzero := hp.rank _ hi
    rw [above] at hzero
    apply hr.rank
    by_contra! hge
    rw [if_pos hge] at hzero
    contradiction
  · exact fun a b k he => hp.project _ _ _ (hr.project a b k he)
  · rw [one_mul]
    exact hn.trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ hl))

theorem ordinary_child (h : Child F H L M s) (hp : s.Represents F.graph x y) (hm : M ≤ K) :
    OrdinaryPart F.graph x y (dimension H) K 1 := by
  cases s with
  | visit Z =>
    obtain ⟨V,_,he,hu,hs,_⟩ := h
    have hlt : cycleRank Z.graph < dimension H :=
      (dim_le hs).trans_lt (by omega)
    exact ordinary_visit hu.run (hu.length.trans hm)
      (fun a ha i => (hu.updates a ha i).trans hm) hlt hp
  | bridge a b =>
    change a = b at h
    subst b
    exact ⟨.bridge a a,fun i => by simp,hp,rfl,by rw [Chain.size,one_mul]; omega⟩
  | join s t => exact False.elim h

theorem ordinary_bridge (h : Run G x w y) (hl : w.length ≤ 1) (hu : BoundUpdates G K) :
    OrdinaryPart G x y r K 1 := by
  obtain ⟨hs,hr⟩ := bridge (H := ⊥) h hl hu
  exact ⟨.bridge x.stock y.stock,hs,hr,rfl,by rw [Chain.size,one_mul]; omega⟩

end VASS.Ordinary.Raw.Terminal.Outer
