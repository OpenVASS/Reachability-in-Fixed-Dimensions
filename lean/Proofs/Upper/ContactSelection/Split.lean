import Statements.ContactSelection
import Proofs.Upper.LineContacts.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}
variable {V E N B M : ℕ} {τ : Fin n → Fin V} {I : Finset (Fin d)}

theorem collision {s : Set (Fin n)} (h : ¬ Set.InjOn τ s) :
    ∃ v ∈ s, ∃ u ∈ s, u < v ∧ τ u = τ v := by
  unfold Set.InjOn at h
  push Not at h
  obtain ⟨u,hu,v,hv,he,hn⟩ := h
  rcases lt_or_gt_of_ne hn with ht|ht
  · exact ⟨v,hv,u,hu,ht,he⟩
  exact ⟨u,hu,v,hv,ht,he.symm⟩

theorem extremes {s : Set (Fin n)} (h : ¬ Set.InjOn τ s) :
    ∃ j ∈ s, ∃ k ∈ s, ∃ u ∈ s, ∃ v ∈ s, u < v ∧ τ u = τ v ∧
      (∀ z ∈ s, j ≤ z) ∧ (∀ z ∈ s, z ≤ k) ∧
      Set.InjOn τ {z ∈ s | v < z} := by
  classical
  let w := univ.filter fun v => v ∈ s ∧ ∃ u ∈ s, u < v ∧ τ u = τ v
  have hw : w.Nonempty := by
    obtain ⟨v,hv,hv'⟩ := collision h
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv,hv'⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image w id hw
  obtain ⟨hs,u,hu,he,he'⟩ := (mem_filter.mp hv).2
  have hn : (univ.filter fun z => z ∈ s).Nonempty :=
    ⟨v,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨j,hj,hl⟩ := exists_min_image _ id hn
  obtain ⟨k,hk,hr⟩ := exists_max_image _ id hn
  refine ⟨j,(mem_filter.mp hj).2,k,(mem_filter.mp hk).2,u,hu,v,hs,he,he',
    fun z hz => hl z (mem_filter.mpr ⟨mem_univ _,hz⟩),
    fun z hz => hr z (mem_filter.mpr ⟨mem_univ _,hz⟩),?_⟩
  by_contra hc
  obtain ⟨b,hb,a,ha,ht,ht'⟩ := collision hc
  exact hb.2.not_ge (hmax b (mem_filter.mpr ⟨mem_univ _,hb.1,a,ha.1,ht,ht'⟩))

theorem split (ho : OrderedLines J α m a)
    (h : ¬ Set.InjOn τ (touches J α m a l r i)) :
    ∃ j u v k, PoolCut m a τ l r j u v k ∧
      Set.InjOn τ (touches J α m a l (j.val+1) i) ∧
      Set.InjOn τ (touches J α m a (v.val+1) (k.val+1) i) ∧
      Set.InjOn τ (touches J α m a (k.val+1) r i) := by
  obtain ⟨j,hj,k,hk,u,hu,v,hv,ht,he,hmin,hmax,hi⟩ := extremes h
  have hl := hmin u hu
  have hr := hmax v hv
  refine ⟨j,u,v,k,⟨hj.1,hl,ht,hr,hk.2.1,he,
    ho i j u v k hj.2.2 hu.2.2 hv.2.2 hk.2.2 hl ht hr⟩,?_,?_,?_⟩
  · intro z hz
    have h' := hmin z ⟨hz.1,hz.2.1.trans hj.2.1,hz.2.2⟩
    exact ((Nat.succ_lt_succ_iff.mp hz.2.1).not_ge (Fin.le_def.mp h')).elim
  · refine hi.mono ?_
    intro z hz
    exact ⟨⟨hv.1.trans (Nat.le_of_lt hz.1),hz.2.1.trans hk.2.1,hz.2.2⟩,hz.1⟩
  intro z hz
  have h' := hmax z ⟨hk.1.trans (Nat.le_of_lt hz.1),hz.2⟩
  exact ((show k < z from hz.1).not_ge h').elim

end StockPath
end VASS.Ordinary.Raw.Terminal
