import Proofs.Upper.MovingPrices.Errors

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k l u : ℕ} {I J K O : Type}
  {A : Data} {m m' : Moment d I J K O}
  {z q : O → ℝ} {V : K → Frame I} {s : Finset O} {t : Term d I J} {T : O → I → ℤ}
  {b r f θ : ℝ} {i : O} {w : List (Arc d)}

theorem moving_prices : MovingPrices := by
  intro d I J K O iI iK iO m A b hm
  exact ⟨fun z _ hr hz => ⟨hm.move hr hz,m.cost_move z,rfl⟩,
    fun _ => hm.shift,fun r hr => ⟨hm.scale hr,m.cost_scale r⟩,
    hm.reverse,rfl,m.load_reverse _⟩

namespace Moment

variable [Fintype I] [Fintype O]
variable [Fintype K]

theorem Valid.shift_stock (hm : m.Valid A b) (hp : m.permits z)
    (hr : 0 ≤ r) (hz : ∀ i, |z i| ≤ r) (E : ℕ) :
    |z ⬝ᵥ m.output - z ⬝ᵥ m.input| ≤ (A.shiftBound+1:ℕ) * r * m.load E := by
  have he := hm.shift_error hp hr hz E
  have hq := m.charge_error hz
  have hn : 0 ≤ ∑ i, m.fault i := sum_nonneg fun _ _ => abs_nonneg _
  have hw := wear_nonneg hm.count E
  have hu := abs_add_le (z ⬝ᵥ m.output - z ⬝ᵥ m.input - z ⬝ᵥ m.change) (z ⬝ᵥ m.change)
  rw [sub_add_cancel] at hu
  rw [Nat.cast_add,Nat.cast_one,load]
  linarith only [he,hq,hu,mul_nonneg hr hw,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.shiftBound) hr) hn]

theorem Valid.move_stock (hm : m.Valid A b) (hr : 0 ≤ r) (hz : ∀ i, |z i| ≤ r) (E : ℕ) :
    |(m.move z).cost - m.cost - (z ⬝ᵥ m.output - z ⬝ᵥ m.input)| ≤ r * m.load E := by
  rw [cost_move,add_sub_cancel_left,abs_sub_comm]
  exact (m.charge_error hz).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (wear_nonneg hm.count E)) hr)

end Moment

end VASS.Ordinary.Travel.Pricing
