import Proofs.Upper.FragmentCredit.Transfer

/-! The credit is scaled with the nominal stocks. The share
and the spending limit have separate lower bounds. -/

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

theorem Rating.ready (hg : Rating V T R x F γ) (hf : F.Valid G A)
    (hr : R ⊆ T) (hy : y-x ∈ V) (hh : Qualifies V x F debt.visit) (hP : P ≤ L)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hd : 1 ≤ (L+1 : ℝ)*δ) (hl : 1 ≤ (L+1 : ℝ)*ρ) :
    (debt.pledge T δ (σ*γ) ρ).Ready G A V R (σ • y) F.first F.last
      (scaled σ F.moves) L := by
  refine ⟨⟨hP.trans (Nat.le_succ _),hd,hl⟩,?_,one_offer debt.admitted hδ.le,
    hh.adjusted hr hg hy hσ hσ' hδ hδ' hρ hρ'⟩
  intro k ha hb v hv
  change debt.visit.letter.admits v
  rw [hh.1]
  exact hf.include_moves _ ha hb v hv

theorem fragment_credit : FragmentCredit := by
  constructor
  · intro d P V T R x F
    obtain ⟨r,hr⟩ := Rating.exists_rating V T R x F
    exact ⟨r,hr,hr.le_gap⟩
  intro d P L G A V T R x y F B r δ ρ σ hf hr hy hg
  exact hg.ready hf hr hy

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
