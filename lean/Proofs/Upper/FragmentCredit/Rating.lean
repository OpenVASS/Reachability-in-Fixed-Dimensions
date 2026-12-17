import Statements.FragmentCredit
import Proofs.Upper.DonorClose.Theorem

/-! Each positive rating has a witnessing subset. Its value
is independent of the order used to choose that subset. -/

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

namespace Rating

theorem le_gap (h : Rating V T R x F γ) : γ ≤ gap V R x := by
  rcases h.nonneg.eq_or_lt with hh|hh
  · exact hh.ge.trans (gap_nonneg ..)
  obtain ⟨S,hS,rfl,_⟩ := h.witness hh
  exact gap_mono hS

theorem exists_rating (V : Space d) (T R : Finset (Fin d)) (x : Stock d) (F : Visit d P) :
    ∃ r, Rating V T R x F r := by
  classical
  let J := R.powerset.filter fun S =>
    0 < gap V S x ∧ ¬ DeterminesAt V T R F.letter F.moves (gap V S x)
  by_cases hj : J.Nonempty
  · obtain ⟨S,hS,he⟩ := J.exists_max_image (fun S => gap V S x) hj
    obtain ⟨hr,h₀,h₁⟩ := Finset.mem_filter.mp hS
    refine ⟨gap V S x,h₀.le,?_,fun _ => ⟨S,Finset.mem_powerset.mp hr,rfl,h₁⟩⟩
    intro U hu hl
    by_contra hh
    exact hl.not_ge (he U (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hu,h₀.trans hl,hh⟩))
  refine ⟨0,le_rfl,?_,fun h => (lt_irrefl _ h).elim⟩
  intro S hs hl
  by_contra hh
  exact hj ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hl,hh⟩⟩

theorem positive_le (h : Rating V T R x F γ) (hs : S ⊆ R)
    (hn : ¬ DeterminesAt V T R F.letter F.moves (gap V S x)) : gap V S x ≤ γ :=
  le_of_not_gt fun hl => hn (h.above S hs hl)

theorem unique (h : Rating V T R x F γ) (h' : Rating V T R x F θ) : γ = θ := by
  rcases lt_trichotomy γ θ with hl|he|hl
  · obtain ⟨S,hs,rfl,hn⟩ := h'.witness (h.nonneg.trans_lt hl)
    exact (hl.not_ge (h.positive_le hs hn)).elim
  · exact he
  obtain ⟨S,hs,rfl,hn⟩ := h.witness (h'.nonneg.trans_lt hl)
  exact (hl.not_ge (h'.positive_le hs hn)).elim

end Rating

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
