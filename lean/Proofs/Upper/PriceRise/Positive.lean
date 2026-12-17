import Proofs.Upper.PriceRise.Prices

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

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Limits.positive_loss (h : Limits A m C) (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U) (hb : b ≤ m)
    (ha : X.above s P 1) (ht : m ≤ T) (he : (X.low P T s.last).Nonempty) :
    -X.cost s ≤ C^2*T*X.initial G s U P A.precision := by
  have hu := hx.lowOut_nonneg T (fun _ hi => zero_le_one.trans
    (hx.toFollows.above hp ha hx.good.last_mem hi))
  linarith only [hu,h.low hh hx hn hp hb ha ht he]

theorem Limits.positive_site (h : Limits A m C) (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U) (hb : b ≤ m)
    (ha : X.above s P 1) (hi : i ∈ P) (hq : 1 ≤ q) (he : q ≤ (X s.last).price i) :
    q * (X s.last).output i ≤ C^3 * (max (X.cost s) 0 + q*X.initial G s U P A.precision) := by
  let p := (X s.last).price i
  let T := max m p
  have hm := h.mpos
  have hc := h.pos
  have hq' := zero_le_one.trans hq
  have h₀ : 1 ≤ p := hq.trans he
  have ht : T ≤ C*p := max_le
    (h.room.trans (le_mul_of_one_le_right hc.le h₀)) (le_mul_of_one_le_left
      (zero_le_one.trans h₀) h.one)
  have hi' : i ∈ X.low P T s.last := Track.mem_low.mpr ⟨hi,le_max_right ..⟩
  have h₁ := h.low hh hx hn hp hb ha (le_max_left ..) ⟨i,hi'⟩
  have h₂ := hx.le_lowOut (T:=T) (fun _ hj => zero_le_one.trans
    (hx.toFollows.above hp ha hx.good.last_mem hj)) hi (le_max_right ..)
  let Φ := X.initial G s U P A.precision
  have h₃ : 0 ≤ Φ := hx.initial_nonneg _ _
  have h₄ : p*(X s.last).output i ≤ max (X.cost s) 0 + p*(C^3*Φ) := by
    change p*(X s.last).output i ≤ X.lowOut s P T at h₂
    change X.lowOut s P T ≤ X.cost s + C^2*T*Φ at h₁
    linarith only [h₁,h₂,le_max_left (X.cost s) 0,
      mul_le_mul_of_nonneg_right ht (mul_nonneg (sq_nonneg C) h₃)]
  have h₅ := decrease_factor h₄ hq' he (le_max_right _ _)
  change q*(X s.last).output i ≤ C^3*(max (X.cost s) 0 + q*Φ)
  linarith only [h₅,le_mul_of_one_le_left (le_max_right (X.cost s) 0) (one_le_pow₀ (n:=3) h.one)]

theorem Limits.positive_output (h : Limits A m C) (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U) (hb : b ≤ m)
    (ha : X.above s P 1) (hw : W ⊆ P) (hq : 1 ≤ q) (he : ∀ i ∈ W, q ≤ (X s.last).price i) :
    q*X.finish s W ≤ C^4 * (max (X.cost s) 0 + q*X.initial G s U P A.precision) :=
  h.collect hx (hw.trans (hp.trans (G.roots_sub s U)))
    (add_nonneg (le_max_right _ _) (mul_nonneg (zero_le_one.trans hq) (hx.initial_nonneg _ _)))
    (fun i hi => h.positive_site hh hx hn hp hb ha (hw hi) hq (he i hi))

end VASS.Ordinary.Travel.Pricing
