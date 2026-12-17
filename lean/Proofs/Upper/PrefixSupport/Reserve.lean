import Proofs.Upper.PrefixSupport.Price

/-! Uniform stock protection through any subsequent prefix choice.
The proof uses the original travel budget even on omitted tests. -/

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

theorem later_budget (hc : Subcones J (cs++E::es)) (hv : Visits G A a b cs)
    (he : Visits G A b j (E::es)) (hb : Budget J p (moves (cs++E::es))) :
    Budget J p E.moves := by
  rw [moves_append,moves_cons] at hb
  cases he with
  | cons _ hes =>
    exact (hb.trans (omit_left (hc.left.total hv))).trans
      (omit_right (Subcones.total (fun _ h => hc.right _ (List.mem_cons_of_mem E h)) hes))

theorem leave_half (hm : M₀ ≤ x i₀) (hp : travel Finset.univ p ≤ M₀/2)
    (ht : Preserves p t) (hu : u <+: t) : M₀/2 ≤ x i₀ + u.sum i₀ := by
  have hs := (ht.2 i₀).trans ((le_travel (Finset.mem_univ _) _).trans hp)
  linarith only [debit hu i₀,(abs_le.mp (Ledger.abs_sum t i₀)).1,hm,hs]

theorem later_cost (ht : Preserves p (q++t)) (hp : travel Finset.univ p ≤ U₁)
    (hβ : 0 ≤ β) (hk : 0 ≤ K₃) (hl : K₃ ≤ B₀) (h₁ : B₀*(β*U₁) ≤ α) :
    K₃*travel Finset.univ (scaled β t) ≤ α := by
  have h₂ : travel Finset.univ (q++t) ≤ travel Finset.univ p := mass_le fun i _ => ht.2 i
  rw [travel_append] at h₂
  have h₃ := (le_add_of_nonneg_left (travel_nonneg _ q)).trans (h₂.trans hp)
  rw [weighted_travel hβ]
  exact (mul_le_mul hl (mul_le_mul_of_nonneg_left h₃ hβ)
    (mul_nonneg hβ (travel_nonneg ..)) (hk.trans hl)).trans h₁

theorem outside_four (hα : 0 ≤ α) (h : γ ≤ U₁) (ha : α*U₁ ≤ M₀/4)
    (hs : 0 ≤ s₀) (hl : 4*ρ ≤ B₀) (h₀ : B₀*s₀ ≤ M₀)
    (hx : M₀ ≤ δ) (hy : M₀ ≤ γ) (hm : 0 ≤ M₀) :
    ρ*s₀ + α*γ ≤ δ ∧ 2*(ρ*s₀) + α*γ ≤ γ := by
  have h₁ := (mul_le_mul_of_nonneg_right hl hs).trans h₀
  have h₂ := (mul_le_mul_of_nonneg_left h hα).trans ha
  constructor <;> linarith

end VASS.Ordinary.Raw.Terminal.Redemption
