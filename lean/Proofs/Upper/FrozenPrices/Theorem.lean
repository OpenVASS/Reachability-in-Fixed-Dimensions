import Proofs.Upper.FrozenPrices.Net

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Runs.charge_self (hx : Runs X G s U A b) (E : ℕ) :
    X.charge G s U U E = X.bill G s U E := by
  simp [Track.charge,Track.bill,Track.load_eq hx.toFollows,Track.net]

theorem Runs.net_charge (hx : Runs X G s U A b) (hv : V ⊆ U) (E : ℕ) :
    X.net G s U + X.measure s E ≤ 2*X.charge G s U V E := by
  have he : X.net G s (U \ V) + X.net G s V = X.net G s U :=
    sum_sdiff hv
  rw [Track.charge]
  linarith only [he,hx.net_bound hv,Track.measure_nonneg hx E,X.discrepancy_nonneg s V,
    X.net_nonneg G s (U \ V)]

theorem frozen_prices : FrozenPrices := by
  intro d I J K O _ _ _ _ X G s U V A b δ hx hv hd hc ho
  exact ⟨hx.freeze hv hc ho hd,hx.net_charge hv _,hx.charge_self _⟩

end VASS.Ordinary.Travel.Pricing
