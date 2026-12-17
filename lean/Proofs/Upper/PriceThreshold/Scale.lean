import Proofs.Upper.PriceThreshold.Low

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}

theorem expensive_pos (hm : 2*(A.expense:ℝ) + 2 ≤ m) : 0 < m := by
  linarith only [hm,Nat.cast_nonneg (α:=ℝ) A.expense]

theorem cost_floor (hm : 2*(A.expense:ℝ) + 2 ≤ m) (hb : b ≤ m) (ht : m ≤ T) :
    T⁻¹*(b + A.expense*T) ≤ m := by
  have h₀ := Nat.cast_nonneg (α:=ℝ) A.expense
  have h₁ := (expensive_pos hm).trans_le ht
  rw [inv_mul_eq_div,div_le_iff₀ h₁]
  linarith only [hb,ht,h₁,mul_le_mul_of_nonneg_right hm h₁.le,mul_nonneg h₀ h₁.le]

variable [DecidableEq O] [Fintype O]

noncomputable def Track.retained (X : Track d I J K O) (P : Finset O) (T : ℝ) :=
  (X.suppress (X.low P T) T).scale T⁻¹

theorem Follows.retained_start (hx : Follows X G s U) (hp : P ⊆ G.roots s U) (hg : s.good) (T : ℝ) :
    (X.retained P T).start s (P \ X.low P T s.last) = X.start s (P \ X.low P T s.lo) := by
  have he := hx.earlier_low (T:=T) hp hg.last_mem hg.lo_mem (mem_times.mp hg.last_mem).1
  have hs := sdiff_subset_sdiff (Subset.rfl : P ⊆ P) he
  unfold Track.start stock
  rw [← sum_subset hs (f:=(X.retained P T s.lo).input)]
  · exact sum_congr rfl fun i hi => by
      simp only [Track.retained,Track.scale,Moment.scale,Track.suppress,Moment.drop,Moment.move,
        if_neg (mem_sdiff.mp hi).2]
  intro i hi hn
  have h : i ∈ X.low P T s.lo :=
    by_contra fun h => hn (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  simp only [Track.retained,Track.scale,Moment.scale,Track.suppress,Moment.drop,if_pos h]

theorem Track.retained_above (X : Track d I J K O) (P : Finset O) (s : Span)
    (hT : 0 < T) : (X.retained P T).above s P 1 := by
  intro i hi
  change 1 ≤ T⁻¹ * (X.suppress (X.low P T) T s.lo).price i
  rw [price_suppress,inv_mul_eq_div,one_le_div hT]
  split
  · exact le_rfl
  next h => exact (lt_of_not_ge fun h' => h (mem_low.mpr ⟨hi,h'⟩)).le

variable [Fintype I] [Fintype K]

theorem Runs.retained_initial (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U) (T : ℝ) (E : ℕ) :
    (X.retained P T).initial G s (U \ X.low P T s.last) (P \ X.low P T s.last) E ≤
      X.start s (P \ X.low P T s.lo) + X.bill G s (U \ P) E := by
  rw [Track.initial,hx.toFollows.retained_start hp hx.good T,low_rest (X.low_sub P T _)]
  exact add_le_add le_rfl (add_le_add (X.load_suppress s (X.low P T) T E) le_rfl)

omit [Fintype K] in
theorem Runs.retained (hx : Runs X G s U A b) (hp : P ⊆ G.roots s U)
    (hm : 2*(A.expense:ℝ) + 2 ≤ m) (hb : b ≤ m) (ht : m ≤ T) (ha : X.above s P (-T)) :
    Runs (X.retained P T) G s (U \ X.low P T s.last) A m := by
  have h₀ := (expensive_pos hm).trans_le ht
  have h := hx.toFollows.activation hp hx.good ha
  exact ((h.runs hx h₀.le).scale (inv_nonneg.mpr h₀.le)).weaken (cost_floor hm hb ht)

end VASS.Ordinary.Travel.Pricing
