import Proofs.Upper.TrackCost.Ends

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}

variable [Fintype I] [Fintype K] [Fintype O]

theorem Runs.exchange_error (hx : Runs X G s U A b) (hd : 0 ≤ δ) (hz : ∀ t ∈ s.times, ∀ i, |z t i| ≤ δ)
    (hm : G.moves s U X z) (E : ℕ) :
    |X.exchange s z - X.ends G s U z| ≤ δ * X.load s E := by
  rw [abs_sub_comm,hm.ends_eq hx.toFollows,Track.exchange,Track.load,
    total,total,total,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t ht => ?_)
  exact ((X t).charge_error (hz t ht)).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Moment.wear_nonneg (hx.valid _ ht).count E)) hd)

theorem Runs.admissible_bound (hx : Runs X G s U A b) (hd : 0 ≤ δ) (hz : ∀ t ∈ s.times, ∀ i, |z t i| ≤ δ)
    (hm : Admissible X G s U z) (E : ℕ) :
    |X.ends G s U z| ≤ (A.shiftBound+1:ℕ) * δ * X.load s E := by
  rw [(hm.1.moves X).ends_eq hx.toFollows,Track.load,total,total,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t ht => ?_)
  exact (hx.valid _ ht).shift_stock (hm.2 _ ht) hd (hz _ ht) E

theorem Runs.exchange_bound (hx : Runs X G s U A b) (hd : 0 ≤ δ) (hz : ∀ t ∈ s.times, ∀ i, |z t i| ≤ δ)
    (hm : G.moves s U X z) (E : ℕ) :
    |X.exchange s z| ≤ 2*δ*X.bill G s U E := by
  have he := abs_add_le (X.exchange s z - X.ends G s U z) (X.ends G s U z)
  rw [sub_add_cancel] at he
  rw [Track.bill]
  linarith only [he,hx.exchange_error hd hz hm E,hx.ends_bound Subset.rfl hz,
    mul_nonneg hd (hx.load_nonneg E)]

theorem track_cost : TrackCost := by
  intro d I J K O iI iK iO X G s U A b δ z hx hd hz hm
  exact ⟨hx.exchange_error hd hz hm _,hx.ends_bound Subset.rfl hz,
    fun hp => hx.admissible_bound hd hz hp _⟩

end VASS.Ordinary.Travel.Pricing
