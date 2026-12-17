import Proofs.Upper.MixedProjection.Locate
import Proofs.Upper.MixedProjection.Theorem

/-! The alphabet of the entering graph controls the cost of every
mixed visit on the actual word. The product need not preserve a
bounded alphabet on its own. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F I D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {i j : Fin d} {A' J Z : Journey d} {js : List (Journey d)} {bs : List (Arc d)}
variable {P : ℕ}

namespace Outer

theorem mixed_visits :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (n P s h U : ℕ),
      d ≤ n → P ≤ n → Alphabet G P → A.Good G s h U →
      ∀ js bs, ComponentRoute A.word A.start A.word A.finish js bs →
      ∀ J ∈ js, ∃ u v, A.word = (u++J.word)++v ∧ Run G A.start u J.start ∧
        Run G J.finish v A.finish ∧ J.graph ⊆ J.word ∧
        ∀ i ∈ A.after, BothSigns J.graph i →
          ∃ Z f, MixedProduct J Z A.waiting i f n s (elementary c n) := by
  obtain ⟨c,hc⟩ := mixed_projection
  refine ⟨c,?_⟩
  intro d G A n P s h U hd hp ha hu js bs hr J hj
  have hs := hr.slots J hj
  have hw := hr.local_words (List.Subset.refl _) J hj
  have hG := hu.run.subset
  have hJ := hs.sub.trans hG
  obtain ⟨u,v,he,h₁,h₂⟩ := visit_run hr.itinerary hr.slots hr.bridges hj
  refine ⟨u,v,he,h₁.mono hG,h₂.mono hG,hw,?_⟩
  intro i hi hsign
  have h₀ := hu.small i hi
  rw [he] at h₀
  have hb : Limited J.graph J.start J.word i s := visit_bound (h₁.mono hG) hJ h₀
  have hl := (ha.2 A.word hG J hs).1.trans hp
  have hv : BoundUpdates J.graph n := fun _ h j => (ha.1 _ (hJ h) j).trans hp
  exact hc J A.waiting i n s hd hl hv hs.strong hs.run (visit_paid hs hw) (hu.progress.1 hi)
    hsign hb

theorem mixed_visit :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (n P s h U : ℕ),
      d ≤ n → P ≤ n → Alphabet G P → A.Good G s h U → Cancels A.word A.after →
      ∃ J i Z f u v, Slot A.word J ∧ J.graph ⊆ J.word ∧
        A.word = (u++J.word)++v ∧ Run G A.start u J.start ∧ Run G J.finish v A.finish ∧
        i ∈ A.after ∧ BothSigns J.graph i ∧
        MixedProduct J Z A.waiting i f n s (elementary c n) := by
  obtain ⟨c,hc⟩ := mixed_visits
  refine ⟨c,?_⟩
  intro d G A n P s h U hd hp ha hu ho
  obtain ⟨js,bs,hr⟩ := component_split _ _ _ _ (hu.run.restrict (List.Subset.refl _))
  obtain ⟨J,hj,hconflict⟩ := ho.visit hr (List.Subset.refl _)
  obtain ⟨i,hi,hm⟩ := hconflict.both
  obtain ⟨u,v,he,h₁,h₂,hw,h⟩ := hc G A n P s h U hd hp ha hu js bs hr J hj
  obtain ⟨Z,f,hZ⟩ := h i hi hm
  exact ⟨J,i,Z,f,u,v,hr.slots _ hj,hw,he,h₁,h₂,hi,hm,hZ⟩

end Outer
end VASS.Ordinary.Raw.Terminal
