import Proofs.Upper.PriceReduction.Represent

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

omit [DecidableEq O] in
theorem Runs.deviation_nonneg (hx : Runs X G s U A b) : 0 ≤ X.deviation s :=
  total_nonneg fun t ht => sum_nonneg fun a _ =>
    mul_nonneg ((hx.valid t ht).count a) (Frame.error_nonneg ..)

theorem Runs.discrepancy_le (hx : Runs X G s U A b) (hv : V ⊆ U) (E : ℕ) :
    X.discrepancy s V ≤ X.charge G s U V E := by
  rw [Track.charge]
  exact le_trans (le_trans (le_add_of_nonneg_left (Track.measure_nonneg hx E))
    (le_add_of_nonneg_right (hx.regular.sub (inside.refl s) hv).sum_nonneg))
    (le_add_of_nonneg_right (X.net_nonneg ..))

theorem Runs.charge_nonneg (hx : Runs X G s U A b) (hv : V ⊆ U) (E : ℕ) :
    0 ≤ X.charge G s U V E := (X.discrepancy_nonneg ..).trans (hx.discrepancy_le hv E)

omit [Fintype O] [DecidableEq O] in
theorem Track.measure_refine (X : Track d I J K O) (s : Span) (F : ℕ → K → Frame I) (E : ℕ) :
    (X.refine F).measure s E + X.deviation s = X.measure s E + (X.refine F).deviation s := by
  simp only [measure,deviation,total,Moment.wear,wear,mul_add,sum_add_distrib,refine,Moment.refine]
  ring

theorem Runs.charge_refine (hx : Runs X G s U A b) (V : Finset O) (F : ℕ → K → Frame I) (E : ℕ) :
    (X.refine F).charge G s U V E ≤ X.charge G s U V E + (X.refine F).deviation s := by
  have he := X.measure_refine s F E
  rw [Track.charge,Track.charge]
  change (X.refine F).measure s E + X.discrepancy s V + G.sum s V + X.net G s (U \ V) ≤ _
  linarith only [he,hx.deviation_nonneg]

theorem Runs.charge_bound (hx : Runs X G s U A b) (hv : V ⊆ U) (hd : 0 ≤ δ) (hδ : δ ≤ θ)
    (hc : θ * (X.refine F).deviation s ≤
      2*(X.cost s + δ * X.discrepancy s V +
        A.factor S*θ*(X.net G s U + X.measure s A.precision))) :
    θ * (X.refine F).charge G s U V A.precision ≤
      2*X.cost s + A.chargeFactor S * θ * X.charge G s U V A.precision := by
  have ht := hd.trans hδ
  have h₁ := mul_le_mul_of_nonneg_left (hx.charge_refine V F A.precision) ht
  have h₂ := mul_le_mul hδ (hx.discrepancy_le hv A.precision)
    (X.discrepancy_nonneg ..) ht
  have h₃ := mul_le_mul_of_nonneg_left (hx.net_charge hv A.precision)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (A.factor S)) ht)
  unfold Data.chargeFactor
  push_cast
  linarith only [h₁,h₂,h₃,hc]

end VASS.Ordinary.Travel.Pricing
