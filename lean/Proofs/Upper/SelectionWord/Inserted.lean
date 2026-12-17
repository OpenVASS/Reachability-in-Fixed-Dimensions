import Proofs.Upper.SelectionWord.Exit
import Proofs.Upper.PlacedStops.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G K w u v : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}


theorem Portions.through (hp : Portions G B p q α u W F ps) (hd : 0 < D) (hi : i ∈ W)
    (hn : ¬Reaches α (inserted D T ps ++ w) i T) :
    α i + effect (inserted D T ps ++ w) i = α i + effect (u ++ w) i ∧
      ¬Reaches α (u ++ w) i T := by
  obtain ⟨hf,hu⟩ := hp.unhit hd hi (fun h => hn (h.early w))
  have he := hp.unchanged D T hf
  refine ⟨by rw [effect_append,effect_append,he],fun h => ?_⟩
  obtain ⟨a,b,hw,hb⟩ := h.later hu
  apply hn
  exact Reaches.join ⟨a,b,hw,by rw [Pi.add_apply,he];exact hb⟩

theorem Portions.traverse (hp : Portions G B A.start.pc q (marking A.start) u A.waiting F ps)
    (ha : A.Good G s h U) (he : A.word = u ++ w) (ht : T ≤ h)
    (hd : 0 < D) (hw : Walk G q w A.finish.pc) :
    Relaxed G A.start.pc A.finish.pc A.waiting A.opened (marking A.start) (marking A.finish)
      (inserted D T ps ++ w) T := by
  refine ⟨(hp.walk D T).append hw,Finset.sdiff_subset,?_,?_,?_⟩
  · intro i hi
    by_contra hn
    apply (hp.through hd (Finset.sdiff_subset hi) hn).2
    rw [← he]
    exact (ha.hits i hi).mono ht
  · intro a b hab i hi hbefore
    by_contra! hn
    have miss := hbefore.no_hit (hn.trans_le (Int.natCast_nonneg T))
    rcases List.append_eq_append_iff.mp hab with ⟨c,rfl,hc⟩|⟨c,hc,_⟩
    · rw [(hp.through hd hi miss).1] at hn
      exact hn.not_ge (actual ha.run (S := A.waiting) (x := marking A.start)
        (fun _ _ => rfl) (u++c) b (by rw [he,hc,List.append_assoc]) i hi)
    · exact hn.not_ge (hp.nonnegative hd (fun _ _ => Int.natCast_nonneg _) hc hi miss)
  · intro i hi hn
    rw [(hp.through hd hi hn).1,← he]
    exact (ha.run.effect_eq i).le

end VASS.Ordinary.Raw.Terminal
