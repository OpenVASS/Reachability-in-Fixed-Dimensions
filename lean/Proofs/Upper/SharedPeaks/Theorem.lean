import Proofs.Upper.SharedPeaks.Trace

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

theorem Register.Stops.walk_of {R : List (Arc d) → Site d → Prop} (h : Stops G p w q t R) :
    Walk G p w q := by
  induction h with
  | nil => exact .nil _
  | edge ha _ ih => exact .cons ha ih
  | stop _ _ _ ih => exact ih

theorem Share.Follows.relaxed (h₀ : Follows A.waiting (marking A.start) D T A.word w)
    (ha : A.Good G s h U) (ht : T ≤ h) (hw : Walk G A.start.pc w A.finish.pc) :
    Relaxed G A.start.pc A.finish.pc A.waiting A.opened (marking A.start) (marking A.finish)
      w T := by
  refine ⟨hw,Finset.sdiff_subset,?_,?_,?_⟩
  · intro i hi
    by_contra hn
    exact h₀.missed i (mem.mpr ⟨Finset.sdiff_subset hi,hn⟩) ((ha.hits i hi).mono ht)
  · intro u v he i hi hb
    by_contra! hn
    exact hn.not_ge (h₀.safe _ _ he _ (mem.mpr
      ⟨hi,hb.no_hit (hn.trans_le (Int.natCast_nonneg T))⟩))
  · intro i hi hn
    rw [h₀.same i (mem.mpr ⟨hi,hn⟩)]
    exact (ha.run.effect_eq i).le

theorem shared_peaks : SharedPeaks := by
  intro d G A s h U M T t ha ht hs
  refine ⟨hs.sites,?_⟩
  intro D S B hd hb
  obtain ⟨u,hu,hc⟩ := Share.enter G A.start.pc B hd (W := A.waiting) (α := marking A.start)
    (fun _ _ => Int.natCast_nonneg _)
  obtain ⟨v,hv,hf⟩ := hs.trace ha.run hd hb (x := A.start) (.nil _) hc
  have hw : Register.Stops G A.start.pc (u++v) A.finish.pc t (GuardedAt A B) :=
    (Register.Stops.walk hu).append hv
  obtain ⟨_,_,_,h⟩ := Register.code hw hd S (fun _ => ⟨0,hd⟩)
  have hr := hf.relaxed ha (hb.trans ht) hw.walk_of
  refine ⟨_,_,h.printed,h.printed.transfer hr,?_,?_⟩
  · intro i
    rw [h.printed.same]
    exact hf.residue i
  intro a j b he
  exact GuardedAt.project Register.original (h.atStop a j b he)

end VASS.Ordinary.Raw.Terminal
