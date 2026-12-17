import Statements.VisitSlices
import Proofs.Upper.VisitWord.Theorem

/-! The same letter works at every cut of a component. Use the control
and the actual marking at the requested cut when committing an inventory. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping

variable {d P a b c i j k T L : ℕ} {G u v w : List (Arc d)} {C : Chunk d}
  {J : Journey d} {x y : Config d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m : List (Stock d)} {W : Finset (Fin d)}

theorem pool_segment (hj : Slot G J) (hl : J.graph.length ≤ P) (hv : BoundUpdates J.graph P)
    (hu : Run G C.start u J.start) (he : C.word = (u ++ J.word) ++ v)
    (hm : OfferedList G C u.length (u.length+J.word.length) m) :
    ∃ Q : Letter d P, let D : Visit d P := ⟨u.length,u.length+J.word.length,Q,m⟩
                     D.Valid G C ∧ PoolAt G C D := by
  obtain ⟨Q,_,hq⟩ := Letter.exists_letter hj hl hv C.waiting
  let D : Visit d P := ⟨u.length,u.length+J.word.length,Q,m⟩
  have hp : PoolAt G C D := by
    intro k ha hb T ht z hz
    obtain ⟨y,hy⟩ := CutStock.state (hu.append hj.word) k
    have hy' : Run G C.start (C.word.take k) y := by
      rw [he,List.take_append_of_le_length (by rw [List.length_append]; exact hb)]
      exact hy
    have hh := (hq _ (Visit.control hj hu he ha hb hy') (marking y) z).2 hz
    let Y : Site d := ⟨J.graph,C.waiting,y.pc,marking y,z,∅⟩
    refine ⟨Y,⟨⟨hl.trans (Nat.le_add_right ..),fun _ h i => (hv _ h i).trans
      (Nat.le_add_right ..),fun _ _ => Int.natCast_nonneg _,.inr ⟨Finset.empty_subset _,
      hh.enlarge (Nat.le_add_left ..)⟩⟩,hj.sub,rfl,⟨_,hy',rfl,rfl⟩,?_⟩,rfl⟩
    exact fun _ hi => ht _ (Finset.mem_sdiff.mp hi).1
  refine ⟨Q,⟨Nat.le_add_right ..,by simp [he],hm,?_,hp _ (Nat.le_add_right ..) le_rfl⟩,hp⟩
  rintro k ha hb z ⟨y,hy,ho⟩
  exact (hq _ (Visit.control hj hu he ha hb hy) _ _).1 ho

theorem PoolsAt.nil : PoolsAt G C ([] : List (Visit d P)) := by
  intro _ h
  contradiction

theorem PoolsAt.cons (hd : PoolAt G C D) (ht : PoolsAt G C cs) : PoolsAt G C (D::cs) := by
  intro E h
  rcases List.mem_cons.mp h with rfl | h
  · exact hd
  exact ht E h

end VASS.Ordinary.Raw.Terminal.Outer
