import Statements.PairInduction
import Proofs.Upper.RankPass.Run
import Proofs.Upper.RankPass.Label
import Proofs.Upper.Carry.Theorem

/-! The internal and initial passes use the same changes. They differ
in the labels introduced on entry and the obligations left at exit. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d}

theorem internal_pass : InternalPass := by
  intro a
  obtain ⟨c,hc⟩ := run a 0 0
  refine ⟨c,?_⟩
  intro r k t hk scan lower d L α F v hv
  let P := fun Z => ∃ i ∈ v.items, F i = Z
  obtain ⟨u,hu,sz⟩ := internal_label (P := P) hv.ready (fun i hi => ⟨i,hi,rfl⟩)
  obtain ⟨K,hK,M,Y,hl,hm,hy,ans⟩ :=
    hc hk scan lower (by simp) hv.pos hv.dim hv.first hv.last le_rfl rfl
      (Carry.fits hv.pos le_rfl) hu (sz.le.trans hv.size)
  refine ⟨K,hK,M,Y,hl,hm,hy,fun old => ans ?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact old i hi

theorem top_pass : TopPass := by
  intro a
  obtain ⟨b,g,hg⟩ := top_label
  obtain ⟨c,hc⟩ := run a b g
  refine ⟨c,?_⟩
  intro r k t hk scan lower d L s hd hs
  obtain ⟨e,eq,hl,fit,u,hu,sz⟩ := hg hd hs
  obtain ⟨K,hK,_,_,_,_,_,ans⟩ :=
    hc hk scan lower (fun _ => hd) hs.positive hs.dim hs.first hs.last hl eq fit hu sz
  exact Chain.Exec.weaken (ans (fun _ h => h.elim)) hK

theorem lower_six : ∃ c, ∀ t, c ≤ t → Lower 6 3 t := by
  obtain ⟨c,hc⟩ := carry_five
  refine ⟨c+2,?_⟩
  intro t ht d L α F v hv
  obtain ⟨K,hK,ans⟩ := hc F v hv
  have pad : cutoff 3 c L ≤ cutoff 3 c (max L t) :=
    F_mono _ (elementary_mono _ (le_max_left _ _))
  exact ⟨K,hK.trans (pad.trans (cutoff_two le_rfl (ht.trans (le_max_right ..)))),ans⟩

theorem lower_step (a : ℕ) :
    ∃ c, ∀ r k t, c ≤ t → 2 ≤ k → Paced false r k a → Lower r k t → Lower (r+2) (k+1) t := by
  obtain ⟨c,hc⟩ := internal_pass a
  refine ⟨c+2,?_⟩
  intro r k t ht hk scan lower d L α F v hv
  obtain ⟨K,hK,ans⟩ := hc r k t hk scan lower F v hv
  exact ⟨K,hK.trans (cutoff_two (by omega : 3 ≤ k+1) (ht.trans (le_max_right ..))),ans⟩

theorem Lower.increase {l : ℕ} (h : Lower r k t) (he : k ≤ l) : Lower r l t := by
  intro d L α F v hv
  obtain ⟨K,hK,ans⟩ := h F v hv
  exact ⟨K,hK.trans (iter_index he 2 _),ans⟩

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
