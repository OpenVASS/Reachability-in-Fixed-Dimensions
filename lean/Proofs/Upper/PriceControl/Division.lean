import Proofs.Upper.PriceControl.Paste

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}
    {pick : ℕ → Span} {D₀ : Span → Layout O} {α β : ℝ}

theorem Division.paste (hd : s.divides Q) (hs : s.selects Q pick)
    (hh : ∀ r ∈ Q, Division X G (D₀ r) r U δ) :
    Division X G (Layout.paste pick D₀) s U δ := by
  have h (t) (ht : t ∈ s.times) := hh (pick t) (hs t ht).1
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_,?_⟩
  · intro i hi t ht he
    obtain ⟨he,hc⟩ := not_or.mp he
    have hl := hs.link ht (not_not.mp he)
    simp only [Layout.paste,← not_not.mp he]
    exact (h t (link_left ht)).regular.steady i hi t hl hc
  · exact fun i hi t ht => (h t ht).regular.nonneg i hi t (hs t ht).2
  · exact fun i hi t ht => (h t ht).left i hi t (hs t ht).2
  · exact fun i hi t ht => (h t ht).right i hi t (hs t ht).2
  · intro i hi t ht he
    by_cases e : pick t = pick (t+1)
    · exact Or.inr ((h t (link_left ht)).refines i hi t (hs.link ht e) he)
    exact Or.inl e
  · intro i hi a ha t ht he
    have hc := (h a ha).calm.refines (Layout.paste_refines hd hs (hs a ha).1 D₀ U)
    have ht' := (hs t ht).2
    rw [← Layout.same_paste he] at ht'
    exact hc i hi a (hs a ha).2 t ht' he

theorem Division.combine (hd : s.divides Q) {w : Span → ℝ}
    (hh : ∀ r ∈ Q, ∃ H, Division X G H r U δ ∧ H.sum r U ≤ w r) :
    ∃ H, Division X G H s U δ ∧ H.sum s U ≤ ∑ r ∈ Q, w r := by
  letI : Nonempty (Layout O) := ⟨G⟩
  choose! D₀ he hw using hh
  obtain ⟨pick,hs⟩ := hd.selection
  exact ⟨_,Division.paste hd hs he,(hd.paste_sum hs D₀ U).le.trans (sum_le_sum hw)⟩

theorem Division.trans {H' : Layout O} (he : Division X H H' s U δ)
    (hh : Division X G H s U T) : Division X G H' s U δ :=
  ⟨he.toBacks,he.refines.trans hh.refines,he.calm⟩

theorem Division.unscale (he : Division (X.scale c) G H s U δ) (hc : 0 < c)
    (h : δ ≤ c*θ) : Division X G H s U θ :=
  ⟨⟨he.regular,he.left,he.right⟩,he.refines,he.calm.unscale hc h⟩

theorem Division.unshift (he : Division (X.shift z) G H s U δ) (hz : G.fixed s U z) :
    Division X G H s U δ :=
  ⟨⟨he.regular,he.left,he.right⟩,he.refines,he.calm.unshift (hz.refines he.refines)⟩

end VASS.Ordinary.Travel.Pricing
