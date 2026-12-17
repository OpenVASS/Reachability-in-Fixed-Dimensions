import Proofs.Upper.TrackTransform.Shift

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

variable [DecidableEq O]

namespace Activation

theorem small (ha : Activation X G s U V R₀ c δ) (hd : 0 ≤ δ)
    (ht : t ∈ s.times) (i : O) : |X.deduction R₀ t i| ≤ δ := by
  by_cases hi : i ∈ R₀ t
  · simpa [Track.deduction,hi] using ha.bound t ht i hi
  simp [Track.deduction,hi,hd]

theorem moves (ha : Activation X G s U V R₀ c δ) :
    G.moves s U X (X.deduction R₀) := by
  intro i hi t ht he hq
  have h : i ∈ R₀ t ↔ i ∈ R₀ (t+1) :=
    ⟨fun h => by_contra fun hn => (ha.opens i hi t ht he h hn).1.ne hq,
      ha.shrinks i hi t ht he⟩
  simp [Track.deduction,h,hq]

variable [Fintype O]

theorem joins (ha : Activation X G s U V R₀ c δ) (hx : Follows X G s U)
    (hi : i ∈ V) (ht : t ∈ s.links) (he : ¬ G.cut i t) :
    Joins (X.suppress R₀ c) i t := by
  have hu := ha.subset hi
  have h := hx.joins i hu t ht he
  by_cases h₂ : i ∈ R₀ (t+1)
  · have h₁ := ha.shrinks i hu t ht he h₂
    constructor <;> simp [Track.suppress,Moment.drop,h₁,h₂]
  by_cases h₁ : i ∈ R₀ t
  · obtain ⟨he₁,he₂⟩ := ha.opens i hu t ht he h₁ h₂
    have hm := h.matchStock.symm.trans (h.jump he₁.ne)
    constructor <;> simp [Track.suppress,Moment.drop,Moment.move,Track.deduction,h₁,h₂,hm,he₂]
  constructor <;> simp [Track.suppress,Moment.drop,Moment.move,Track.deduction,h₁,h₂,
    h.order,h.matchStock]
  exact fun hne => h.matchStock.symm.trans (h.jump hne)

theorem live (ha : Activation X G s U V R₀ c δ) (hx : Follows X G s U) (ht : t ∈ s.times) :
    (X.suppress R₀ c t).live V := by
  intro i hi
  by_cases hu : i ∈ U
  · have h := ha.covers t ht (mem_sdiff.mpr ⟨hu,hi⟩)
    simp [Track.suppress,Moment.drop,h]
  obtain ⟨hl,hr,hg⟩ := hx.live t ht i hu
  simp [Track.suppress,Moment.drop,Moment.move,hl,hr,hg]

theorem follows (ha : Activation X G s U V R₀ c δ) (hx : Follows X G s U) :
    Follows (X.suppress R₀ c) G s V := by
  refine ⟨hx.regular.sub (inside.refl s) ha.subset,fun _ ht => ha.live hx ht,
    fun _ hi _ ht he => ha.joins hx hi ht he,?_,?_⟩
  · intro i hi t ht
    simp only [Track.suppress,Moment.drop,Moment.move]
    split
    · exact hx.regular.nonneg i (ha.subset hi) t ht
    exact hx.left i (ha.subset hi) t ht
  intro i hi t ht
  simp only [Track.suppress,Moment.drop,Moment.move]
  split
  · exact hx.regular.nonneg i (ha.subset hi) t ht
  exact hx.right i (ha.subset hi) t ht

variable [Fintype I]

theorem runs (ha : Activation X G s U V R₀ c δ) (hx : Runs X G s U A b) (hd : 0 ≤ δ) :
    Runs (X.suppress R₀ c) G s V A (b+A.expense*δ) := by
  refine ⟨ha.follows hx.toFollows,hx.good,hx.width,?_⟩
  intro t ht
  have hs (i) : |(-X.deduction R₀ t) i| ≤ δ := by
    rw [Pi.neg_apply,abs_neg]
    exact ha.small hd ht i
  apply ((hx.valid t ht).move hd hs).drop
  intro i hi
  simp [Moment.move,Track.deduction,hi]

end Activation

end VASS.Ordinary.Travel.Pricing
