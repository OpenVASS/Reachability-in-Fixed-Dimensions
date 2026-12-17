import Proofs.Upper.FaceSections.Revise

/-! The retained prefix, supply, and payment sections still meet
their original promises with the enlarged elementary constant. -/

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

theorem face_sections : FaceSections := by
  obtain ⟨c,hc⟩ := section_request
  obtain ⟨e,he⟩ := face_residual
  obtain ⟨g,hg⟩ := section_price c e
  refine ⟨g,?_⟩
  intro d P B n a b j k K G A H T R x cs vs es J m s r E hG hI hB hk hr hR hv hu hw
    hn hp ha hs hl hx hy
  obtain ⟨ds,f,g,p,q,t,h⟩ := hc G A T R x cs vs es s hk hr hR hv hu hw hn hp
    (ha.trans hs) hl hx hy
  have hb := section_budget h hI hB
  obtain ⟨u,w,hu',hw',ht,hz,_,h₁,h₂,hf⟩ := he G A H J T R (cs++vs++es) m t r hG
    ((hv.append hu).append hw) hI hn h.large h.silent h.zero hb ha
  obtain ⟨p',q',h'⟩ := revised_sections h (ha.trans hs) (hg d n P B) hu' hw' ht hz h₁
    (h₂.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)))
  exact ⟨_,_,_,_,_,_,h',hf⟩

end VASS.Ordinary.Raw.Terminal.Redemption
