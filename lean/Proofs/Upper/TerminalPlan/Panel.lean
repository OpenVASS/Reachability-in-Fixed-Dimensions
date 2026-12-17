import Proofs.Upper.TerminalPlan.Sites

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel Linear Linear.Ordered

noncomputable section

variable {d h l r s k K c M N P R W S Q T D E H p q : ℕ}
  {I J : Type} {F : I → Journey d} {Y : J → Site d} {G : List (Arc d)}
  {U V : Finset (Fin d)} {A : Resources}


theorem Sides.Proposed.ready {Z : Spine d l r} {x y : Config d} {B : Sides d}
    (h : B.Proposed G Z V x y Y s A.height A.S D) (ha : A.Valid s c K) (hd : d ≤ s)
    (hy : ∀ t, A.Lists (Y t)) : B.Ready G Z V x y c A.M A.W A.S A.Q A.T D := by
  cases B with
  | fixed L B E F =>
    obtain ⟨ha',hb,hl,hb',he,hf⟩ := h
    exact ⟨ha',hb,hl.trans ha.binary,hb'.trans ha.binary,he,hf⟩
  | scanned U U' t u =>
    obtain ⟨ht,hu,hx,he,hg,hr⟩ := h
    exact ⟨ht.trans ha.size,hu.trans ha.size,fun i hi => (hx i hi).trans ha.binary,
      fun i hi => (he i hi).trans ha.binary,hg.ready ha hd hy,hr.ready ha hd hy⟩

theorem Panel.Proposed.ready {Z : Panel d l r} (h : Z.Proposed Y s A.height A.S)
    (ha : A.Valid s c K) (hy : ∀ t, A.Lists (Y t)) :
    Z.Ready c A.M A.W A.S A.Q A.T :=
  ⟨h.valid.dim.trans ha.size,h.valid.count.trans ha.size,h.valid.width.trans ha.size,
    h.run,h.valid.enlarge ha.binary,h.basis,h.levels,
    fun p i => (h.norm p i).trans ha.binary,h.base,h.records,
    h.sides.ready ha h.valid.dim hy⟩

theorem Panel.Original.enlarge {Z : Panel d l r} {X : History d l}
    (h : Z.Original X s E) (hs : s ≤ M) : Z.Original X M E := by
  have he : 2^s ≤ 2^M := Nat.pow_le_pow_right (by decide) hs
  refine ⟨h.visits,h.sides,h.start,h.finish,?_⟩
  intro k
  have u := h.actual k
  exact ⟨u.run,u.cover,u.length.trans he,fun e a i => (u.updates e a i).trans he,
    u.entry,u.exit⟩

theorem Lineup.Proposed.prepared {L : Lineup d h} (hp : L.Proposed F Y s A.height A.S)
    (ha : A.Valid s c K) (hd : d ≤ s) (hf : ∀ i, A.Offers (F i)) (hy : ∀ t, A.Lists (Y t)) :
    L.Prepared c A.M A.R A.N A.W A.S A.Q A.T :=
  ⟨hd.trans ha.size,hp.count.trans ha.size,fun j => (hp.lengths j).trans ha.size,
    fun i => (hp.first i).trans ha.exterior,fun i => (hp.last i).trans ha.exterior,
    fun j => (hp.low j).low ha hf,fun i => (hp.high i).ready ha hy,hp.left,hp.right⟩

end
end VASS.Ordinary.Raw.Terminal
