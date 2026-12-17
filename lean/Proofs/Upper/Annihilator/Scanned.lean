import Proofs.Upper.Annihilator.Fixed

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Finset

noncomputable section

variable {d l r D L B M S P R W Q T c p q : ℕ} {G : List (Arc d)} {J U : Finset (Fin d)}
  {A : Spine d l r} {x y u v : Stocking d} {f : ℕ → Row d} {E F : End d}

namespace Panel

variable {I : Panel d l r} {Z : Fin d → Row d}

variable {H : Submodule ℝ (Stock d)} {s t : List (Slice d)} {Lft Rgt : SideData d}
  {V : Finset (Fin d)}

def Supplied (G : List (Arc d)) (J U : Finset (Fin d)) (H : Submodule ℝ (Stock d))
    (M W S Q T D p q : ℕ) (x : Stocking d) (s : List (Slice d)) (B : SideData d) :=
  ∃ t, Compiled G J U H (ticketSize M) W W S Q T D p q (fun i => x i) t B ∧
    Segment.reference t = Slice.reference s ∧ Segment.total t = Slice.total s ∧
    ∀ a E, Slice.Design J E a s → Segment.Design J E a t

theorem Supplied.execute {X : Type} [Fintype X] {h : X → ℕ} {z : Stocking d}
    (hb : Supplied G J U H M W S Q T D p q x s Lft) (hh : (∑ i, h i) ≤ S)
    (hu : Allows M D x u) (hx : ∀ i ∈ U, x i ≤ 2^M) (hl : Solved Lft h T Q u z) :
    ∃ v, Oriented G J h S Q T W W D p q u z v ∧ Stage.original v = Slice.reference s := by
  obtain ⟨t,hb,he,_⟩ := hb
  obtain ⟨e,a,hf,ha,hs⟩ := hl
  obtain ⟨v,hv,hv'⟩ := hb.realizes h e u a z hh hf (fun i hi => hu.small (hx i hi)) ha hs
  exact ⟨v,hv,hv'.trans he⟩

theorem Ready.use_scanned (hi : I.Ready c M W S Q T) (he : I.ends = .scanned U V s t)
    (hz : I.Level Z M) (hs : 2^M ≤ S) (sc : Scale P R W S Q T)
    (ha : Supplied I.old.graph I.active U I.stem.space M W S Q T I.period I.old.start.pc
      (I.stem.node 0) I.left s Lft)
    (hb : Supplied (back I.old.graph) I.active V I.stem.space M W S Q T I.period I.old.finish.pc
      (I.stem.node (Fin.last l)) I.right t Rgt) :
    I.Use (pair Lft Rgt) Z M S Q T := by
  have had := hi.sides
  rw [he,Sides.Ready] at had
  obtain ⟨_,_,hu,hv,_,_⟩ := had
  intro X Y _ Z' h v n z x y hw hJ hh hin hx hy hlev left right
  obtain ⟨w,hw',ew⟩ := ha.execute hh hx hu left
  obtain ⟨u,hu',eu⟩ := hb.execute hh hy hv right
  have hex := hi.exterior (s := w) (t := u) hz hx hy hlev
    (by rw [he];exact ew) (by rw [he];exact eu)
  rw [← hJ] at hex hw' hu'
  exact interval_run _ _ Z' _ P R W W S T Q _ _ h v n z x y w u _
    sc le_rfl hh (hi.correct hs hJ) hi.basis hi.levels (weights hw) hin hex hw' hu'

theorem Ready.built_scanned (hi : I.Ready c M W S Q T) (he : I.ends = .scanned U V s t)
    (hz : I.Level Z M) (hs : 2^M ≤ S) (sc : Scale P R W S Q T)
    (ha : Supplied I.old.graph I.active U I.stem.space M W S Q T I.period I.old.start.pc
      (I.stem.node 0) I.left s Lft)
    (hb : Supplied (back I.old.graph) I.active V I.stem.space M W S Q T I.period I.old.finish.pc
      (I.stem.node (Fin.last l)) I.right t Rgt) :
    I.Built (pair Lft Rgt) Z M S Q T := by
  have hu : I.Use (pair Lft Rgt) Z M S Q T := hi.use_scanned he hz hs sc ha hb
  obtain ⟨s',hl,_,hsl,htl⟩ := ha
  obtain ⟨t',hr,_,hsr,htr⟩ := hb
  refine ⟨hz,?_,?_,?_,?_,?_,?_,?_,?_,?_,hu⟩
  · intro i
    rw [marks,he]
    cases i
    · exact hl.mark
    · exact hr.mark
  · rintro (_|_)
    · exact hl.span
    · exact hr.span
  · rintro (_|_)
    · exact hl.init
    · exact hr.init
  · rintro (_|_)
    · exact hl.old
    · exact hr.old
  · intro i
    rw [he]
    cases i
    · exact hl.shift.trans hsl
    · exact hr.shift.trans hsr
  · intro a h
    rw [he,Sides.Design] at h
    rintro (_|_)
    · exact hl.tests _ _ (htl _ _ h.1)
    · exact hr.tests _ _ (htr _ _ h.2)
  · rintro (_|_)
    · exact ⟨hl.vars.trans room_le,hl.rows.trans room_le⟩
    · exact ⟨hr.vars.trans room_le,hr.rows.trans room_le⟩
  · rintro (_|_) i j
    · exact (hl.adds i j).trans (Nat.pow_le_pow_right (by decide) room_le)
    · exact (hr.adds i j).trans (Nat.pow_le_pow_right (by decide) room_le)
  · rintro (_|_) i j
    · exact (hl.fits i j).trans (Nat.pow_le_pow_right (by decide) room_le)
    · exact (hr.fits i j).trans (Nat.pow_le_pow_right (by decide) room_le)

end Panel
end
end VASS.Ordinary.Raw.Terminal
