import Proofs.Upper.DatedPrices.Place

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Finset Matrix Span Shorten
open scoped Classical

variable {d h t a n E M L p k j R : ℕ} {I J K : Type} {A : Data} {b m : ℝ}
    {T : K → Term d I J} {F W : Account I} {date : K → ℕ} {x : K → ℝ}
    {y : I → ℝ} {U V P : Finset I} {i : I} {u : K}

namespace Dated

def span (h : ℕ) : Span := ⟨0,h⟩

theorem times (h : ℕ) : (span h).times = range h := by
  ext t
  simp [span]

def layout (y : I → ℝ) : Layout I := ⟨fun _ _ => False,fun i _ => y i⟩

theorem nested [Fintype I] (h : ℕ) (y : I → ℝ) : (layout y).Nested (span h) univ := by
  intro _ _ _ _ _ _
  exact Or.inl (fun _ he => he)

theorem roots (h : ℕ) (y : I → ℝ) (P : Finset I) [Fintype I] :
    P ⊆ (layout y).roots (span h) univ :=
  fun i _ => Layout.mem_roots.mpr ⟨mem_univ i,fun _ _ => id⟩

theorem capped (ho : F.Ordered h) : ∃ y, F.Capped h y := by
  refine ⟨fun i => ∑ t ∈ range h, (F.input t i + F.output t i),?_⟩
  intro t ht
  have he (i : I) := single_le_sum (f:=fun t => F.input t i + F.output t i)
    (s:=range h) (fun a ha => add_nonneg (ho.left a (mem_range.mp ha) i)
      (ho.right a (mem_range.mp ha) i)) (mem_range.mpr ht)
  exact ⟨fun i => (le_add_of_nonneg_right (ho.right t ht i)).trans (he i),
    fun i => (le_add_of_nonneg_left (ho.left t ht i)).trans (he i)⟩

variable [Fintype I] [DecidableEq I]

theorem runs (hf : Dated F h date T x A b) (hw : W.Joined F h) (hy : F.Capped h y) :
    Runs (track W date T x) (layout y) (span h) univ A b := by
  have ht {a} (ha : a ∈ (span h).times) : a < h := (mem_times.mp ha).2
  have he := hw.ceiling y hy
  refine ⟨⟨⟨fun _ _ _ _ _ => rfl,?_⟩,?_,?_,?_,?_⟩,hf.time,hf.width,
    fun _ ha => hf.valid hw (ht ha)⟩
  · exact fun i _ _ _ => (hw.left 0 hf.time i).trans ((he 0 hf.time).1 i)
  · exact fun _ _ i hi => False.elim (hi (mem_univ i))
  · intro i _ a ha _
    have h₀ : a+1 < h := (mem_links.mp ha).2
    exact ⟨hw.rate a h₀ i,congrFun (hw.matchStock a h₀) i,hw.jump a h₀ i⟩
  · exact fun i _ a ha => (he a (ht ha)).1 i
  exact fun i _ a ha => (he a (ht ha)).2 i

end Dated

end VASS.Ordinary.Travel.Pricing
