import Proofs.Upper.FragmentCredit.Rating

/-! A sponsor needs all true comparisons of the client.
Enlarging an allowance preserves these comparisons, so a whole
visit may be used in place of a marked fragment. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}

variable {E F' : Visit d P} {es : List (Visit d P)} {x₀ y₀ z₀ : Stock d}
    {i₀ : Fin d} {U₀ : ℕ}

open Linear.Selection
variable {J : Letter d B} {a₀ b₀ c₀ θ γ : ℝ} {v₀ w₀ : Allowance d}
variable {Λ : Finset (Fee d B)} {X' : ℕ} {es' : List (Visit d P)}
variable {vs us fs gs : List (Visit d P)} {k₀ e₀ K₁ K₂ E₁ E₂ E₃ : ℕ}
    {m₁ m₂ u₁ u₂ v₁ v₂ : List (Stock d)} {Ω : Finset (Letter d P)}
variable {bs : List (Visit d P)} {r₀ z₁ z₂ : Stock d}
    {m₀ p₀ q₀ r₁ r₂ t₁ t₂ : List (Stock d)}
variable {r₃ B₀ s₀ M₀ U₁ K₃ A₀ : ℝ} {Z₀ : Reservation d}

namespace Plain

variable {debt : Sponsor d P} {funds : List (Sponsor d P)} {y₁ y₂ : Stock d}
variable {zs ys ts as' bs' : List (Site d)} {Y₀ Y₁ : Site d}

namespace Qualifies

theorem of_equal (hm : mark V x E = mark V x F) : Qualifies V x F E :=
  ⟨congrArg Prod.fst hm,same_bits (F := fees) hm⟩

theorem of_budget (he : E.letter = F.letter) (hb : Budget F.letter E.moves F.moves) :
    Qualifies V x F E :=
  ⟨he,fun _ _ h => h.trans (fees_below.mpr hb _)⟩

theorem trans (h : Qualifies V x F E) (h' : Qualifies V x E F') :
    Qualifies V x F F' := by
  refine ⟨h'.1.trans h.1,?_⟩
  intro S i hi
  have hh := h'.2 S i
  rw [h.1] at hh
  exact hh (h.2 S i hi)

theorem face (h : Qualifies V x F E)
    (hf : Face V (fees F.letter) (allowance F.moves) (gap V S x) v₀) :
    Face V (fees E.letter) (allowance E.moves) (gap V S x) v₀ := by
  rw [h.1]
  exact ⟨hf.1,hf.2.1,fun i hi => hf.2.2 i (lt_of_not_ge fun hh =>
    hi.not_ge (h.2 S i hh))⟩

theorem failure (h : Qualifies V x F E)
    (hf : ¬ DeterminesAt V T R F.letter F.moves (gap V S x)) :
    ¬ DeterminesAt V T R E.letter E.moves (gap V S x) :=
  fun he => hf fun v w hv hw => he v w (h.face hv) (h.face hw)

theorem share (h : Qualifies V x F E) (hr : R ⊆ T) (hg : Rating V T R x F γ) :
    Share V T R (fees F.letter) x (allowance F.moves) (allowance E.moves) γ 1 1 := by
  refine ⟨hr,hg.nonneg,⟨zero_lt_one,le_rfl⟩,⟨zero_lt_one,le_rfl⟩,?_,hg.above⟩
  intro S _ _ i hi
  rw [one_mul]
  exact h.2 S i hi

theorem adjusted (h : Qualifies V x F E) (hr : R ⊆ T) (hg : Rating V T R x F γ)
    (hy : y-x ∈ V) (hσ : 0 < σ) (hσ' : σ ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    Share V T R (fees E.letter) (σ • y) (allowance (scaled σ F.moves))
      (allowance (scaled δ E.moves)) (σ*γ) δ ρ := by
  have hm : Represents V R (σ • y - σ • x) :=
    ⟨_,by rw [← smul_sub]; exact V.smul_mem σ hy,fun _ _ => rfl⟩
  have hs := (h.share hr hg).restrict (a₁ := σ • allowance F.moves)
    (Finset.Subset.refl R) rfl hσ hσ' hδ hδ' hm (fun _ => le_rfl)
  rw [h.1,allowance_scaled hσ.le,allowance_scaled hδ.le]
  rw [mul_one] at hs
  exact ⟨hs.subset,hs.credit,hs.size,⟨hρ,hρ'⟩,hs.covers,hs.determines⟩

end Qualifies

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
