import Proofs.Upper.MergePeaks.Prefixes

/-! The support of a permitted site is unchanged by a nonnegative
rescaling. Sorting the two lists by their first available cuts
allows both original orders, with either order in case of a tie. -/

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

def scaleSite (β : ℝ) (Y : Site d) : Site d := {Y with move := β • Y.move}

theorem scaled_site (hy : Permitted G A M h k Y₀) (hβ : 0 ≤ β) :
    Permitted G A M h k (scaleSite β Y₀) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hy
  refine ⟨⟨h₁.length,h₁.updates,h₁.legal,?_⟩,h₂,h₃,h₄,h₅⟩
  rcases h₁.offered with ⟨he,ho⟩|⟨he,ho⟩
  · exact .inl ⟨he,ho.scale hβ⟩
  exact .inr ⟨he,ho.scale hβ⟩

theorem scaled_sites (hy : AtPeaks G A M h a b ys) (hβ : 0 ≤ β) :
    AtPeaks G A M h a b (ys.map (scaleSite β)) := by
  induction hy with
  | nil h => exact .nil h
  | cons h₁ h₂ hy _ ih => exact .cons h₁ h₂ (scaled_site hy hβ) ih

theorem merged_sites (h₁ : AtPeaks G A M h a b ys) (h₂ : AtPeaks G A M h a b zs)
    (hn : ys.length+zs.length ≤ n) :
    ∃ ts, AtPeaks G A M h a b ts ∧ MixedList ys zs ts := by
  induction n generalizing a ys zs with
  | zero =>
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst ys
    exact ⟨_,h₂,.empty _⟩
  | succ n ih =>
    cases h₁ with
    | nil => exact ⟨_,h₂,.empty _⟩
    | @cons _ _ k Y ys ha hb hy h₁ =>
      cases h₂ with
      | nil => exact ⟨_,.cons ha hb hy h₁,(MixedList.empty _).symm⟩
      | @cons _ _ l Z zs ha' hb' hz h₂ =>
        simp only [List.length_cons] at hn
        rcases le_total k l with hh|hh
        · obtain ⟨ts,ht,he⟩ := ih h₁ (.cons hh hb' hz h₂) (by simp;omega)
          exact ⟨_,.cons ha hb hy ht,he.cons Y⟩
        obtain ⟨ts,ht,he⟩ := ih (.cons hh hb hy h₁) h₂ (by simp;omega)
        exact ⟨_,.cons ha' hb' hz ht,(he.symm.cons Z).symm⟩

theorem merge_peaks : MergePeaks := by
  intro d M h a b G A us vs β hu hv hβ p q
  obtain ⟨ws,hw,he⟩ := merged_sites (scaled_sites hu hβ) hv le_rfl
  have hm : MixedList p q (ws.map Site.move) := by
    simpa [p,q,scaled,Function.comp_def,scaleSite] using he.map Site.move
  exact ⟨_,hw,by simpa using he.perm.length_eq,hm.perm,fun _ _ _ => hm.paid⟩

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
