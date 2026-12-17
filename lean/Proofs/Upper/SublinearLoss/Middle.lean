import Proofs.Upper.SublinearLoss.Remove

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

namespace Loss

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem middle (ih : Claim d I J K O m n) (h : Scale n m R T q x)
    (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1+1) A)
    (hx : Runs X G s U A m) (hn : G.Nested s U) (hc : G.calm s U X.rate T)
    (hp : P ⊆ G.roots s U) (hu : P.Nonempty) (hi : index X G s U P A.width < n+1)
    (hr : r.inside s) (hg : r.good) (hv : v.inside r) (hw : v.good)
    (hb : G.calm v P X.rate (q^3*x)) (he : Close X G s U P v.lo (m*x)) :
    -X.cost v ≤ 3*q*x * X.bill G s U A.precision +
        3*(T/R^2)*X.interior G r U A.precision := by
  have hs := hv.trans hr
  have h₀ := hx.sub hs hw
  have hp' := hp.trans (Layout.roots_inside hs)
  have hpu := hp.trans (G.roots_sub s U)
  have hf := hx.bill_nonneg A.precision
  have hq := h.qpos
  have ht := h.tpos
  have hd := h.xpos
  have hm := h.mpos
  have hj := (hx.sub hr hg).interior_nonneg A.precision
  have hr' := hrd.take (Nat.le_succ _)
  by_cases hv' : G.roots v (U \ P) = ∅
  · obtain ⟨Y,hy⟩ := root_removal X G v U P A m _ _ _ h₀ hp'
      (by positivity) (by positivity) hw.lo_mem hb (he.sub hs)
    obtain ⟨hy',hc'⟩ := rescale h hy hrd.expense (hc.sub hs Subset.rfl)
    have hs' : (U \ P).card < U.card := by
      have := card_sdiff_add_card_eq_card hpu
      have := card_pos.mpr hu
      omega
    have h₁ := ih.less hr' hy' (hn.sub hs sdiff_subset) hc' hs' hi (h.gain.trans h.rsq) h.coarse
    refine (unscale h h₀ hy h₁).trans (add_le_add ?_ ?_)
    · have h₂ : G.sum v P ≤ X.bill G s U A.precision :=
        (hx.regular.sum_le hs hpu).trans (le_add_of_nonneg_left (hx.load_nonneg _))
      have h₃ : 2*(m*x) ≤ 3*q*x := by
        linarith only [mul_le_mul_of_nonneg_right h.mq hd.le,mul_nonneg hq.le hd.le]
      exact mul_le_mul h₃ h₂ (hx.regular.sub hs hpu).sum_nonneg (by positivity)
    exact mul_le_mul_of_nonneg_left ((hx.sub hr hg).bill_interior hv hw sdiff_subset hv' _)
      (by positivity)
  have hi' : index X G v U (G.roots v U) A.width < n :=
    lt_of_lt_of_le (uncut_more h₀ hp' hv') (Nat.le_of_lt_succ hi)
  have h₁ := ih hr' h₀ (hn.sub hs Subset.rfl) (hc.sub hs Subset.rfl)
    Subset.rfl (hu.mono hp') hi' h.big_gain h.fine
  refine h₁.trans (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
  exact mul_le_mul (h.cheap.trans (le_mul_of_one_le_left hd.le
    (by linarith only [h.qone]))) (hx.bill_sub hs Subset.rfl _) (h₀.bill_nonneg _) (by positivity)

end Loss

end VASS.Ordinary.Travel.Pricing
