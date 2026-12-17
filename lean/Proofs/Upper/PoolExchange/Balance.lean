import Proofs.Upper.PoolExchange.Charge

/-! Replace a dominated summand by the outside draw, and send
the removed summand together with the residual to the outside
pool. Variation is charged after each simultaneous sum. -/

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

theorem swap_payment (hb : Budget I p [y]) (x : Stock d) (t : List (Stock d)) :
    Preserves ((p++t)++[x]) ([p.sum-y+x]++[y+t.sum]) := by
  have h := hb.2
  rw [List.sum_singleton] at h
  apply ((h.append (Preserves.refl t)).append (.refl _)).trans
  have h' := (Preserves.single [p.sum-y,x]).append (Preserves.single (y::t))
  rw [List.sum_cons,List.sum_singleton,List.sum_cons] at h'
  apply Preserves.trans _ h'
  constructor
  · simp only [List.sum_append,List.sum_cons,List.sum_nil]
    ac_rfl
  simp only [expense_append,expense_cons,expense_nil]
  exact le_of_eq (by ac_rfl)

theorem price_multiple (hθ : 0 ≤ θ) (hx : travel Finset.univ [x] ≤ (k:ℝ)) :
    travel Finset.univ [θ • x] ≤ θ*k := by
  rw [show [θ • x] = scaled θ [x] from rfl,travel,expense_scaled hθ,mass_scale]
  exact mul_le_mul_of_nonneg_left hx hθ

theorem price_return (hθ : 0 ≤ θ) (hy : travel Finset.univ [y] ≤ (k:ℝ))
    (t : List (Stock d)) :
    travel Finset.univ [θ • y+t.sum] ≤ θ*k+travel Finset.univ t := by
  have h := single_cost_le ([θ • y]++t)
  rw [List.sum_append,List.sum_singleton,travel_append] at h
  exact h.trans (add_le_add (price_multiple hθ hy) le_rfl)

theorem draw_costs (hk : 1 ≤ k) (hθ : 0 ≤ θ) (he : θ ≤ δ)
    (hα : 0 ≤ α) (hη : 0 < η ∧ η ≤ 1) (hρ : 0 < ρ ∧ ρ ≤ 1)
    (hc : 4*(k:ℝ)*δ ≤ η*ρ*α) :
    θ*k ≤ (1/2)*α ∧ θ*k ≤ η*α ∧ θ*k+(θ*k+δ) ≤ ρ*α := by
  have h₀ := hθ.trans he
  have h₁ : θ*k ≤ (k:ℝ)*δ := by
    rw [mul_comm];exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)
  have h₂ := le_mul_of_one_le_left h₀ (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hη.1.le hρ.2) hα
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hρ.1.le hη.2) hα
  have h₅ := mul_le_of_le_one_left hα hη.2
  constructor
  · linarith only [hc,h₁,h₂,h₃,h₅,h₀]
  constructor
  · linarith only [hc,h₁,h₂,h₃,h₀]
  linarith only [hc,h₁,h₂,h₄,h₀]

theorem exchange_one (hz : Share V Z.older D (fees Z.cone) x (allowance m)
      (allowance Z.deposit) Z.credit Z.share Z.limit)
    (ht : T ⊆ D) (ha : α = gap V T x) (hα : 0 < α) (hk : 1 ≤ k)
    (hy : Draw V I Z m p α k y) (hw : Draw V I Z m p α k z₀)
    (hf : Face V (fees Z.cone) (allowance m) α (allowance t))
    (hθ : 0 ≤ θ) (he : θ ≤ travel Finset.univ t)
    (hr : ∀ i ∈ D, (θ • y) i = (θ • z₀ + t.sum) i)
    (hc : 4*(k:ℝ)*travel Finset.univ t ≤ Z.share*Z.limit*α) :
    ∃ h, I.admits h ∧ Z.Settles V D (scaled (1/2) p ++ t) [h] := by
  obtain ⟨h₁,h₂,h₃⟩ := draw_costs hk hθ he hα.le hz.size hz.fraction hc
  have hb := hw.localBudget θ _ hθ (by norm_num) h₁
  have hw' : Face V (fees Z.cone) (allowance m) α (allowance [θ • z₀+t.sum]) := by
    have h := tight_face ((hw.outerFace.single hθ).add hf)
    simpa only [Prod.fst_add,allowance,List.sum_singleton] using h
  have hl := price_multiple hθ hy.cost
  have h' := settle_draw hz ht ha (hy.outerFace.single hθ) hw' hr (hy.outerBudget θ hθ h₂)
    ((add_le_add hl (price_return hθ hw.cost t)).trans h₃) (swap_payment hb (θ • y) t)
  have hm := hb.1
  rw [List.sum_singleton] at hm
  exact ⟨_,hm.add (hy.localFace.single hθ).letter,h'⟩

end VASS.Ordinary.Raw.Terminal.Redemption
