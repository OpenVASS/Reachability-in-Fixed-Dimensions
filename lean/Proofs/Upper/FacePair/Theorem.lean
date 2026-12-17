import Proofs.Upper.FacePair.Draw

/-! OT Lemma 2. Both orientations are available before choosing
the sign of the discrepancy in the one-dimensional kernel. -/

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

theorem face_pair : FacePair := by
  obtain ⟨u,hu⟩ := integral_face_pair
  obtain ⟨e,he⟩ := pair_price u
  refine ⟨e,?_⟩
  intro d P V D R T I Z x m p r hv hc hb hp hm hd hz ht hr hpos hf K
  obtain ⟨v,w,hv',hw',h₁,h₂,h₃,h₄,h₅⟩ := hu V I D R p r hv hf
  rw [travel_cons Finset.univ v [w]] at h₅
  obtain ⟨hk,hl⟩ := he d P
  exact ⟨v,w,buy_pair hz ht hr hpos hc hb hp hm hd hv' h₁
      ((le_add_of_nonneg_right (travel_nonneg ..)).trans h₅) hk hl,
    buy_pair hz ht hr hpos hc hb hp hm hd hw' h₂
      ((le_add_of_nonneg_left (travel_nonneg ..)).trans h₅) hk hl,h₃,h₄⟩

end VASS.Ordinary.Raw.Terminal.Redemption
