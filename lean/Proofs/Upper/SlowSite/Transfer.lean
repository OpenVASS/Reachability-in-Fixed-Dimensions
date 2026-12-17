import Statements.SlowSite
import Proofs.Upper.PriceControl.Theorem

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

theorem Limits.slow_factor (h : Limits A m C) (hd : 0 < δ) (hs : x ≤ C^2*δ)
    (hu : 1+2*c ≤ m) (hx : 0 ≤ x) :
    (1+2*c)*(2+C*x/δ) ≤ C^5 := by
  have hc := h.pos
  have h₁ : C*x/δ ≤ C^3 := by
    rw [div_le_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left hs hc.le).trans_eq (by ring)
  have h₂ : 2+C*x/δ ≤ C^4 := by
    have h' := h.twice (by decide : 3 < 4)
    linarith only [h',h₁,h.up (by decide : 1 ≤ 3),h.base]
  exact (mul_le_mul (hu.trans h.room) h₂ (by positivity) hc.le).trans_eq (by ring)

theorem Limits.slow_bounds (h : Limits A m C) (hx : 0 < x) (hf : 0 ≤ f) (hw : w ≤ f)
    (he : |g-a₀| ≤ 4*x*f) (hl : -a₀ ≤ C*x*C*w) :
    -g ≤ C^3*x*f ∧ C*(C*w + max a₀ 0/(C*x)) ≤ C^3 * (f + max g 0/x) := by
  have hc := h.pos
  have h₁ := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ C*x*C)
  have h₂ : C^2 + 4*C ≤ C^3 := by
    nlinarith only [h.base,h.twice (by decide : 2 < 3)]
  constructor
  · linarith only [hl,h₁,(abs_le.mp he).1,mul_le_mul_of_nonneg_right h₂ (mul_nonneg hx.le hf),
      mul_le_mul_of_nonneg_right h.one (mul_nonneg hx.le hf)]
  have h₃ : max a₀ 0 ≤ max g 0 + 4*x*f := max_le
    (by linarith only [le_max_left g 0,(abs_le.mp he).1])
    (add_nonneg (le_max_right _ _) (by positivity))
  have h₄ : max a₀ 0/(C*x) ≤ max g 0/x + 4*f := by
    refine (div_le_div₀ (le_trans (le_max_right a₀ 0) h₃) h₃ hx
      (le_mul_of_one_le_left hx.le h.one)).trans_eq ?_
    field_simp
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg C),
    mul_le_mul_of_nonneg_left h₄ hc.le,mul_le_mul_of_nonneg_right h₂ hf,
    mul_le_mul_of_nonneg_right (h.up (by decide : 1 ≤ 3)) (div_nonneg (le_max_right g 0) hx.le)]

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Through.less (hl : Through d I J K O A C N) (he : n ≤ N) : Through d I J K O A C n :=
  fun hu => hl (hu.trans he)

theorem Through.loss (hl : Through d I J K O A C N) (hc : 0 < C) :
    LossThrough d I J K O A C N := fun hu hx hn => (hl hu hx hn).loss hc

theorem Through.scaled (hl : Through d I J K O A C N) (hu : U.card ≤ N)
    (hc : 0 < C) (hx : Runs X G s U A b) (hn : G.Nested s U) (he : b ≤ x) (h₀ : 0 < x) :
    -X.cost s ≤ x*C*X.bill G s U A.precision ∧
    ∃ H, Division X G H s U x ∧
      H.sum s U ≤ C*(C*X.bill G s U A.precision + max (X.cost s) 0/x) :=
  (hl hu (((hx.weaken he).scale (inv_nonneg.mpr h₀.le)).weaken
    (inv_mul_cancel₀ h₀.ne').le) hn).unscale hc h₀

theorem Removal.transfer (hy : Removal X Y G s U P A t b δ x)
    (hh : Division Y G H s (U \ P) T) : Division X G H s (U \ P) T := by
  refine ⟨⟨hh.regular,?_,?_⟩,hh.refines,(hy.calm _ hh.refines _).mp hh.calm⟩
  · intro i hi a ha
    exact (hy.keeps a i (mem_sdiff.mp hi).2).1.ge.trans (hh.left i hi a ha)
  intro i hi a ha
  exact (hy.keeps a i (mem_sdiff.mp hi).2).2.ge.trans (hh.right i hi a ha)

end VASS.Ordinary.Travel.Pricing
