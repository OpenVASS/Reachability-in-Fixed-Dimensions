import Statements.ScanBatch
import Proofs.Upper.PlanarScan.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel Linear Linear.Ordered Linear.Grouping

variable {d l r X Y P D U L M B E K h s N a b : ℕ} {F : Journey d} {G w : List (Arc d)}
    {H : Space d} {J W V : Finset (Fin d)} {R : ℕ → ℕ}
    {T : Track d l} {C : Spine d l r} {A : Middle d} {c : ℕ → Row d} {t : List (Site d)}

theorem Slice.Design.increase {α : Stock d} {u : List (Slice d)} {e f : ℝ}
    (h₀ : Slice.Design J e α u) (he : e ≤ f) : Slice.Design J f α u := by
  induction u generalizing α with
  | nil => trivial
  | cons A t ih =>
    exact ⟨fun i hi b c h => (neg_le_neg he).trans (h₀.1 _ hi b c h),ih h₀.2⟩

theorem Panel.Original.error_le {Z : Panel d l r} {T : History d l}
    (ho : Z.Original T M E) (he : E ≤ N) : Z.Original T M N := by
  have e : (E : ℝ) ≤ N := by exact_mod_cast he
  refine ⟨ho.visits,?_,fun j => (ho.start j).trans e,fun j => (ho.finish j).trans e,?_⟩
  · have h' := ho.sides
    cases h : Z.ends with
    | fixed => trivial
    | scanned =>
      rw [h] at h'
      exact ⟨h'.1.increase e,h'.2.increase e⟩
  intro k
  have hk := ho.actual k
  exact ⟨hk.run,hk.cover,hk.length,hk.updates,fun j => (hk.entry j).trans e,
    fun j => (hk.exit j).trans e⟩

theorem ScanOffer.relax (ho : ScanOffer F H J W V T P M h E t D C c)
    (hm : M ≤ L) (hh : s ≤ h) (he : E ≤ N) : ScanOffer F H J W V T P L s N t D C c := by
  refine ⟨ho.count.trans hm,fun _ hy => (ho.ready _ hy).increase hm,
    ho.span,ho.graph,ho.small,ho.positive,ho.period,?_⟩
  intro I Y X B S hx hs hb hY
  obtain ⟨u,v,hp,ha⟩ := ho.panel Y X B S (hm.trans hx) hs (hb.trans hh) hY
  exact ⟨u,v,hp,ha.error_le he⟩

theorem HasScan.relax (ho : HasScan F H J W V T P M h E)
    (hm : M ≤ L) (hh : s ≤ h) (he : E ≤ N) : HasScan F H J W V T P L s N := by
  obtain ⟨t,r,D,C,c,ht⟩ := ho
  exact ⟨t,r,D,C,c,ht.relax hm hh he⟩

end VASS.Ordinary.Raw.Terminal
