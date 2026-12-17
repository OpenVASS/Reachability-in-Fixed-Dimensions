import Proofs.Upper.SiteDivision.Division

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}
    {l u' : O → ℝ} {c : ℝ}
    {R₀ : ℕ → Finset O} {T : ℝ}
    {g : ℕ → Prop} {f : ℕ → ℝ} {Q : Finset Span}
    {G₀ : Layout O}

variable [DecidableEq O]

namespace Layout

def join (G H : Layout O) (P : Finset O) : Layout O where
  cut i := if i ∈ P then G.cut i else H.cut i
  peak i := if i ∈ P then G.peak i else H.peak i

theorem join_roots (hp : P ⊆ G.roots s U) (H : Layout O) :
    P ⊆ (G.join H P).roots s U := by
  intro i hi
  obtain ⟨hu,hw⟩ := mem_roots.mp (hp hi)
  exact mem_roots.mpr ⟨hu,by simpa [join,hi] using hw⟩

theorem join_nested (hp : P ⊆ G.roots s U) (hn : H.Nested s (U \ P)) :
    (G.join H P).Nested s U := by
  intro t ht i hi k hk
  have h (j) (hj : j ∈ P) : (G.join H P).cell s t j = s.times :=
    full_cell ht (mem_roots.mp (join_roots hp H hj)).2
  by_cases h₁ : i ∈ P
  · exact .inr (by rw [h i h₁]; exact filter_subset ..)
  by_cases h₂ : k ∈ P
  · exact .inl (by rw [h k h₂]; exact filter_subset ..)
  simpa only [cell,join,if_neg h₁,if_neg h₂] using hn t ht i
    (mem_sdiff.mpr ⟨hi,h₁⟩) k (mem_sdiff.mpr ⟨hk,h₂⟩)

theorem join_left (G H : Layout O) (P : Finset O) (s : Span) :
    (G.join H P).sum s P = G.sum s P :=
  sum_congr rfl fun i hi => by simp [join,hi]

theorem join_right (G H : Layout O) (U P : Finset O) (s : Span) :
    (G.join H P).sum s (U \ P) = H.sum s (U \ P) :=
  sum_congr rfl fun i hi => by simp [join,(mem_sdiff.mp hi).2]

theorem add_sum (G : Layout O) (s : Span) (hp : P ⊆ U) :
    G.sum s (U \ P) + G.sum s P = G.sum s U := sum_sdiff hp

end Layout

theorem Division.join (hp : Division X G G₀ s P δ) (hh : Division X G H s (U \ P) δ) :
    Division X G (G₀.join H P) s U δ := by
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_,?_⟩
  all_goals
    intro i hi
    by_cases h : i ∈ P
    · simp only [Layout.join,if_pos h]
      first
      | exact hp.regular.steady i h
      | exact hp.regular.nonneg i h
      | exact hp.left i h
      | exact hp.right i h
      | exact hp.refines i h
      | exact hp.calm i h
    · have he : i ∈ U \ P := mem_sdiff.mpr ⟨hi,h⟩
      simp only [Layout.join,if_neg h]
      first
      | exact hh.regular.steady i he
      | exact hh.regular.nonneg i he
      | exact hh.left i he
      | exact hh.right i he
      | exact hh.refines i he
      | exact hh.calm i he

end VASS.Ordinary.Travel.Pricing
