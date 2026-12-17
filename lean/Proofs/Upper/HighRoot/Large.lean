import Proofs.Upper.HighRoot.Suffix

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

namespace Limits

theorem twice (h : Limits A m C) {a j : ℕ} (ha : a < j) : 2*C^a ≤ C^j := by
  have hb : 2 ≤ C := by linarith only [h.base]
  exact (mul_le_mul_of_nonneg_right hb (pow_nonneg h.pos.le a)).trans
    ((pow_succ' C a).symm.le.trans (h.pow ha))

theorem add_pow (h : Limits A m C) {a j l : ℕ} (ha : a < l) (hj : j < l) :
    C^a+C^j ≤ C^l := by
  have ht := h.twice (max_lt ha hj)
  linarith only [ht,h.pow (le_max_left a j),h.pow (le_max_right a j)]

theorem collect_high (h : Limits A m C) (hf : 0 ≤ f) (hw : 0 ≤ w)
    (he : C^20*w ≤ C^4 * (C^3*(w+f) + C^20*f)) : w ≤ C^5*f := by
  have hc := h.pos
  have hb : C^20*w ≤ C^20*(C^5*f) := by
    have h₁ := mul_le_mul_of_nonneg_right (h.twice (by decide : 7 < 20)) (add_nonneg hw hf)
    have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) h.one) (by positivity : 0 ≤ C^20*f)
    have h₄ := mul_le_mul_of_nonneg_right h.base (by positivity : 0 ≤ C^24*f)
    linarith only [h₁,h₃,h₄,he,show 0 ≤ C^24*f by positivity]
  exact le_of_mul_le_mul_left hb (by positivity)

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem high_prefix (h : Limits A m C) (hl : LossThrough d I J K O A C U.card)
    (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A m) (hn : G.Nested s U) (hp : P ⊆ G.roots s U)
    (ha : X.above s P (C^20)) (hg : X.cost s ≤ 0) (ht : t ∈ s.times) :
    C^20 * stock P (X t).output ≤ C^4 * (C^3*(X.height s P + X.initial G s U P A.precision)
      + C^20 * X.initial G s U P A.precision) := by
  obtain ⟨ht₁,ht₂⟩ := mem_times.mp ht
  let r : Span := ⟨s.lo,t+1⟩
  have hr : r.inside s := ⟨le_rfl,ht₂⟩
  have hr' : r.good := Nat.lt_succ_of_le ht₁
  have hq := one_le_pow₀ (n:=20) h.one
  have hc := h.pos
  have h₁ := h.positive_output hh (hx.sub hr hr') (hn.sub hr Subset.rfl)
    (hp.trans (Layout.roots_inside hr)) le_rfl (fun i hi => hq.trans (ha i hi))
    Subset.rfl hq (fun _ hi => hx.toFollows.above hp ha ht hi)
  have h₂ : max (X.cost r) 0 ≤ C^3*(X.height s P + X.initial G s U P A.precision) := by
    apply max_le
    · by_cases he : t+1 = s.hi
      · rw [show r = s from Span.ext rfl he]
        exact hg.trans (mul_nonneg (by positivity)
          (add_nonneg (hx.height_nonneg _) (hx.initial_nonneg _ _)))
      let u : Span := ⟨t+1,s.hi⟩
      have hs : X.cost r + X.cost u = X.cost s :=
        total_split _ (Nat.le_succ_of_le ht₁) ht₂
      have hu : u.inside s := ⟨Nat.le_succ_of_le ht₁,le_rfl⟩
      linarith only [hs,hg,h.actual_loss hl hx hn hp hu (lt_of_le_of_ne ht₂ he)]
    exact mul_nonneg (by positivity) (add_nonneg (hx.height_nonneg _) (hx.initial_nonneg _ _))
  exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add h₂ (mul_le_mul_of_nonneg_left
    (hx.prefix_initial hr rfl _ _) (by positivity))) (by positivity))

theorem high_loss (h : Limits A m C) (hl : LossThrough d I J K O A C U.card)
    (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A m) (hn : G.Nested s U) (hp : P ⊆ G.roots s U)
    (ha : X.above s P (C^20)) :
    -X.cost s ≤ C^10*X.initial G s U P A.precision := by
  have hc := h.pos
  have hf := hx.initial_nonneg P A.precision
  by_cases hg : X.cost s ≤ 0
  · have he : X.height s P ≤ C^5*X.initial G s U P A.precision := by
      rcases X.height_taken hx.good P with hs | ⟨t,ht,he⟩
      · exact hs.ge.trans ((hx.start_initial _ _).trans (le_mul_of_one_le_left hf (one_le_pow₀ h.one)))
      refine h.collect_high hf (hx.height_nonneg _) ?_
      simpa only [he] using h.high_prefix hl hh hx hn hp ha hg ht
    refine (h.actual_loss hl hx hn hp (inside.refl s) hx.good).trans ?_
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C^3),
      mul_le_mul_of_nonneg_right (h.add_pow (by decide : 8 < 10) (by decide : 3 < 10)) hf]
  exact (neg_nonpos.mpr (le_of_not_ge hg)).trans (by positivity)

end Limits

end VASS.Ordinary.Travel.Pricing
