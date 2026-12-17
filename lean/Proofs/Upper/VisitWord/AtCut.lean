import Statements.VisitWord
import Proofs.Upper.VisitCones.Theorem
import Proofs.Upper.Served.Cut
import Proofs.Upper.FailedSelection.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

variable {C D' : Visit d L} {cs ds us vs : List (Visit d L)}
    {js : List (Journey d)} {bs : List (Arc d)}

theorem AllRaised.later (h : AllRaised G A T a) (hle : a ≤ b) :
    AllRaised G A T b := by
  have he : A.word.take a <+: A.word.take b := by
    simpa only [List.take_take,min_eq_left hle] using List.take_prefix a (A.word.take b)
  obtain ⟨u,hu⟩ := he
  intro i hi
  rw [← hu]
  exact (h i hi).append _

namespace Visit

theorem control (hj : Slot G J) (hu : Run G A.start u J.start)
    (he : A.word = (u ++ J.word) ++ v) (hk : u.length ≤ k) (hk' : k ≤ u.length+J.word.length)
    (hz : Run G A.start (A.word.take k) z) : J.instanceOf.control z.pc := by
  rw [he,List.take_append_of_le_length (by simpa only [List.length_append] using hk'),
    List.take_append,List.take_of_length_le hk] at hz
  obtain ⟨y,hy⟩ := CutStock.state hj.run (k-u.length)
  have heq : y = z := (hy.mono hj.sub).unique (hz.cut_unique hu)
  rw [← heq]
  exact Served.control hy.walk (.inl rfl)

theorem valid (hj : Slot G J) (hl : J.graph.length ≤ L) (hv : BoundUpdates J.graph L)
    (hu : Run G A.start u J.start) (he : A.word = (u ++ J.word) ++ v)
    (hm : OfferedList G A u.length (u.length+J.word.length) m₀) :
    ∃ C : Letter d L, Valid ⟨u.length,u.length+J.word.length,C,m₀⟩ G A := by
  obtain ⟨C,_,hc⟩ := Letter.exists_letter hj hl hv A.waiting
  refine ⟨C,Nat.le_add_right ..,by simp [he],hm,?_,?_⟩
  · rintro k h₁ h₂ v ⟨z,hz,ho⟩
    exact (hc _ (control hj hu he h₁ h₂ hz) _ _).1 ho
  intro T ht v h
  have hh := (hc _ (.inr (.inl rfl)) (marking J.finish) v).2 h
  have hy : Run G A.start (A.word.take (u.length+J.word.length)) J.finish := by
    rw [he,← List.length_append,List.take_left]
    exact hu.append hj.word
  let Y : Site d := ⟨J.graph,A.waiting,J.finish.pc,marking J.finish,v,∅⟩
  refine ⟨Y,⟨⟨hl.trans (Nat.le_add_right ..),fun _ ha i => (hv _ ha i).trans
      (Nat.le_add_right ..),fun _ _ => Int.natCast_nonneg _,.inr ⟨Finset.empty_subset _,
      hh.enlarge (Nat.le_add_left ..)⟩⟩,hj.sub,rfl,⟨_,hy,rfl,rfl⟩,?_⟩,rfl⟩
  exact fun _ hi => ht _ (Finset.mem_sdiff.mp hi).1

end Visit

end VASS.Ordinary.Raw.Terminal
