import Proofs.Upper.PriceRise.Positive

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

theorem Limits.large_site (h : Limits A m C) (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U) (hb : b ≤ m)
    (hq : m ≤ q) (hy : 1 ≤ y) (he : y ≤ x) (hs : ∀ i ∈ P, |(X s.lo).price i| ≤ x)
    (hf : ∀ i ∈ P, q*x ≤ (X s.last).price i) (hi : i ∈ P) :
    q*y*(X s.last).output i ≤ C^3*(max (X.cost s) 0 +
        y*X.start s P + q*y*X.bill G s (U \ P) A.precision) := by
  let p := (X s.last).price i
  have hq' := (h.mpos.trans_le hq).le
  have hy' := zero_le_one.trans hy
  have hx' := hy'.trans he
  have hp' : m ≤ p := (hq.trans (le_mul_of_one_le_right hq' (hy.trans he))).trans (hf i hi)
  have hp'' : x ≤ p := (le_mul_of_one_le_left hx' (h.mone.trans hq)).trans (hf i hi)
  have ha : X.above s P (-p) := fun j hj =>
    le_trans (neg_le_neg hp'') (abs_le.mp (hs j hj)).1
  have hi' : i ∈ X.low P p s.last := Track.mem_low.mpr ⟨hi,le_rfl⟩
  have h₁ := price_threshold X G s U P A b m C p hx hn hp hh h.expense hb hp' h.pos.le ha
    ⟨i,hi'⟩
  have h₂ := hx.le_lowOut (T:=p)
    (fun j hj => (mul_nonneg hq' hx').trans (hf j hj)) hi le_rfl
  have h₃ := hx.low_upper (P:=P) (T:=p) hx' (fun j hj =>
    (abs_le.mp (hs j (Track.mem_low.mp hj).1)).2)
  have h₄ : X.start s (P \ X.low P p s.lo) = 0 := by
    have hl : X.low P p s.lo = P :=
      Subset.antisymm (X.low_sub P p s.lo) (fun j hj =>
        Track.mem_low.mpr ⟨hj,(abs_le.mp (hs j hj)).2.trans hp''⟩)
    simp [hl,Track.start,stock]
  rw [h₄,zero_add] at h₁
  let Z := X.bill G s (U \ P) A.precision
  let g := max (X.cost s) 0
  have hz : 0 ≤ Z := hx.without_nonneg _ _
  have hg : 0 ≤ g := le_max_right _ _
  have hl := hx.start_nonneg P
  have h₅ : p*(X s.last).output i ≤ g+x*X.start s P+p*((C+1)*Z) := by
    unfold Z g
    linarith only [h₁,h₂,h₃,le_max_left (X.cost s) 0]
  have h₆ := decrease_factor h₅ (mul_nonneg hq' hx') (hf i hi)
    (add_nonneg hg (mul_nonneg hx' hl))
  have h₇ : x*(q*(X s.last).output i) ≤ g + x*(X.start s P + q*((C+1)*Z)) := by
    linarith only [h₆]
  have h₈ := decrease_factor h₇ hy' he hg
  have hc := one_le_pow₀ (n:=3) h.one
  have hj : C+1 ≤ C^3 := h.spare.trans (h.pow (by decide))
  change q*y*(X s.last).output i ≤ C^3*(g+y*X.start s P+q*y*Z)
  linarith only [h₈,le_mul_of_one_le_left (add_nonneg hg (mul_nonneg hy' hl)) hc,
    mul_le_mul_of_nonneg_right hj (mul_nonneg (mul_nonneg hq' hy') hz)]

theorem Limits.large_rise (h : Limits A m C) (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U) (hb : b ≤ m)
    (hq : m ≤ q) (hy : 1 ≤ y) (he : y ≤ x) (hs : ∀ i ∈ P, |(X s.lo).price i| ≤ x)
    (hf : ∀ i ∈ P, q*x ≤ (X s.last).price i) :
    q*y*X.finish s P ≤ C^4*(max (X.cost s) 0 +
      y*X.start s P + q*y*X.bill G s (U \ P) A.precision) := by
  have hq' := (h.mpos.trans_le hq).le
  have hy' := zero_le_one.trans hy
  exact h.collect hx (hp.trans (G.roots_sub s U))
    (add_nonneg (add_nonneg (le_max_right _ _) (mul_nonneg hy' (hx.start_nonneg _)))
      (mul_nonneg (mul_nonneg hq' hy') (hx.without_nonneg _ _)))
    (fun _ hi => h.large_site hh hx hn hp hb hq hy he hs hf hi)

theorem price_rise : PriceRise := by
  intro d I J K O _ _ _ _ X G s U P A b m C h hh hx hn hp hb
  exact ⟨fun _ _ _ hq hy he => h.large_rise hh hx hn hp hb hq hy he,
    fun ha => ⟨fun _ hw _ hq => h.positive_output hh hx hn hp hb ha hw hq,
      fun _ ht => h.positive_loss hh hx hn hp hb ha ht⟩⟩

end VASS.Ordinary.Travel.Pricing
