import Proofs.Upper.LocalControl.Margin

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
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem Margin.at_cutoff (h : Margin A m C B L₀) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hs : Loss.steps A.width ≤ n) (hx : Runs X G s U A 1)
    (hh : Division X G H s U (L₀/C^2))
    (hb : X.bill H s U A.precision ≤ C^10 *
      (X.bill G s U A.precision + max (X.cost s) 0/L₀)) :
    Budget X G s U A.precision B (L₀^3) := by
  have hc := h.pos
  have hp := h.lpos
  have hf := hx.bill_nonneg A.precision
  have hv : 0 ≤ L₀/C^2/C^120*C^10 := by positivity
  have hl : -X.cost s ≤ (L₀/C^2/C^120*C^10) * X.bill G s U A.precision := by
    rcases le_total (X.cost s) 0 with hg|hg
    · have hy := variation_loss X H s U A m 1 (C^120) (L₀/C^2)
        (hrd.take (Nat.succ_le_succ hs)) (hh.runs hx) hh.calm h.mone
        h.variation.1 h.variation.2
      rw [max_eq_right hg,zero_div,add_zero] at hb
      rw [mul_assoc (L₀/C^2/C^120)]
      exact hy.trans (mul_le_mul_of_nonneg_left hb (by positivity))
    exact (neg_nonpos.mpr hg).trans (mul_nonneg hv hf)
  apply Budget.make hf (by positivity) hl h.saving hv
  obtain ⟨H',hh',he⟩ := hh.tighten hx.toFollows Subset.rfl (show (0:ℝ) < 1 by norm_num)
  have hf' : H.sum s U ≤ C^10 * (X.bill G s U A.precision + max (X.cost s) 0) :=
    (le_add_of_nonneg_left (hx.load_nonneg _)).trans (hb.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (div_le_self (le_max_right _ _) h.lone)) (by positivity)))
  rw [div_one] at he
  refine ⟨_,hh',he.trans ?_⟩
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_left hf' (by positivity)).trans
    ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right h.tighten
      (add_nonneg hf (le_max_right _ _))))

theorem Margin.above_cutoff (h : Margin A m C B L₀) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hl : LowerRank d I J K O A m C U.card k₀ n) (hx : Runs X G s U A 1) (hk : X.Rank G s U k₀)
    (hr : r.inside s) (hy₀ : Runs X G₀ r U A 1) (he₀ : G₀.Refines G r U)
    (he : L₀ ≤ x)
    (hh : Division X G₀ H r U (x/C^2)) (hn : H.Nested r U)
    (hb : X.bill H r U A.precision ≤ C^10 *
      (X.bill G₀ r U A.precision + max (X.cost r) 0/x))
    (hfar : ∀ t ∈ r.times, ¬Close X G s U U t (x/2)) :
    Budget X G₀ r U A.precision B (L₀^3) := by
  have hc := h.pos
  have he' := h.up (by decide : 1 ≤ 10)
  obtain ⟨hd,_,_,hw⟩ := h.ratio he
  have hb' := hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_self (le_max_right ..) (h.lone.trans he))) (by positivity))
  have h' := (h.toLimits.weaken he').pass hrd (hl.weak hc he') hx hk hr hy₀ he₀ hd hh hn hb'
    (fun t ht hq => hfar t ht (hq.mono Subset.rfl hw))
  have hs : (C^10)^6 ≤ B := by
    rw [← pow_mul]
    exact (h.pow (by decide)).trans h.big
  exact Budget.weak h' (hy₀.bill_nonneg _) (by positivity) hs
    (hs.trans (h.cutoff_ge.trans (h.lpow (by decide))))

end VASS.Ordinary.Travel.Pricing
