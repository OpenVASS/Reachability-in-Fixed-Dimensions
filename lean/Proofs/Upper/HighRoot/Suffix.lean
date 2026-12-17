import Statements.HighRoot
import Proofs.Upper.RootHeight.Reset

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

omit [DecidableEq O] in
theorem Runs.partial_bill (hx : Runs X G s U A b) (hr : r.inside s) (hv : V ⊆ U) (E : ℕ) :
    X.bill G r V E ≤ X.bill G s V E := add_le_add
  (total_inside hr (fun _ ht => Moment.load_nonneg (hx.valid _ ht).count E))
  ((hx.regular.sub (inside.refl s) hv).sum_le hr Subset.rfl)

theorem Runs.prefix_initial (hx : Runs X G s U A b) (hr : r.inside s) (he : r.lo = s.lo)
    (P : Finset O) (E : ℕ) : X.initial G r U P E ≤ X.initial G s U P E := by
  unfold Track.initial Track.start
  rw [he]
  exact add_le_add le_rfl (hx.partial_bill hr sdiff_subset _)

theorem Runs.without_le (hx : Runs X G s U A b) (P : Finset O) (E : ℕ) :
    X.bill G s (U \ P) E ≤ X.initial G s U P E :=
  le_add_of_nonneg_left (hx.start_nonneg P)

theorem Runs.start_initial (hx : Runs X G s U A b) (P : Finset O) (E : ℕ) :
    X.start s P ≤ X.initial G s U P E :=
  le_add_of_nonneg_right (hx.without_nonneg P E)

theorem LossThrough.scale (hl : LossThrough d I J K O A C N) (hu : U.card ≤ N)
    (hm : 0 < m) (hx : Runs X G s U A m) (hn : G.Nested s U) :
    -X.cost s ≤ m*C*X.bill G s U A.precision := by
  have he := hl hu ((hx.scale (inv_nonneg.mpr hm.le)).weaken
    (inv_mul_cancel₀ hm.ne').le) hn
  rw [Track.cost_scale,← mul_neg,inv_mul_eq_div,div_le_iff₀ hm] at he
  exact he.trans_eq (by change C * X.bill G s U A.precision * m = _; ring)

theorem Limits.actual_loss (h : Limits A m C) (hl : LossThrough d I J K O A C U.card)
    (hx : Runs X G s U A m) (hn : G.Nested s U) (hp : P ⊆ G.roots s U) (hr : r.inside s) (hg : r.good) :
    -X.cost r ≤ C^3 * (X.height s P + X.initial G s U P A.precision) := by
  have hy := (hx.reset hp).sub hr hg
  have h₁ := hl.scale le_rfl h.mpos hy (hn.sub hr Subset.rfl)
  rw [X.reset_bill hg (hp.trans (Layout.roots_inside hr))] at h₁
  have hi := hx.initial_nonneg P A.precision
  have hc := h.pos
  have hb : (P.card:ℝ) * X.height s P + X.bill G r (U \ P) A.precision ≤
      C*(X.height s P + X.initial G s U P A.precision) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right
      ((h.card hx (hp.trans (G.roots_sub s U))).trans h.room) (hx.height_nonneg _))
      ((hx.partial_bill hr sdiff_subset _).trans
        ((hx.without_le _ _).trans (le_mul_of_one_le_left hi h.one)))
  rw [show C^3 = C*C*C by ring, mul_assoc (C*C)]
  exact h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_right h.room hc.le) hb
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hx.height_nonneg _))
      ((hx.sub hr hg).without_nonneg _ _)) (mul_nonneg hc.le hc.le))

end VASS.Ordinary.Travel.Pricing
