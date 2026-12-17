import Proofs.Upper.PriceRise.Bounds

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

variable [Fintype I] [Fintype O]

theorem Runs.low_upper (hx : Runs X G s U A b) (hq : 0 ≤ q)
    (he : ∀ i ∈ X.low P T s.lo, (X s.lo).price i ≤ q) :
    X.lowIn s P T ≤ q * X.start s P := by
  have h := (hx.valid _ hx.good.lo_mem).left
  exact (pairing_le_stock h he).trans
    (mul_le_mul_of_nonneg_left (stock_mono (X.low_sub ..) h) hq)

theorem Runs.lowOut_nonneg (hx : Runs X G s U A b) (T : ℝ)
    (he : ∀ i ∈ P, 0 ≤ (X s.last).price i) : 0 ≤ X.lowOut s P T :=
  sum_nonneg fun i hi => mul_nonneg (he _ (Track.mem_low.mp hi).1)
    ((hx.valid _ hx.good.last_mem).right i)

theorem Runs.le_lowOut (hx : Runs X G s U A b) (he : ∀ i ∈ P, 0 ≤ (X s.last).price i)
    (hi : i ∈ P) (ht : (X s.last).price i ≤ T) :
    (X s.last).price i * (X s.last).output i ≤ X.lowOut s P T :=
  single_le_sum (f:=fun j => (X s.last).price j * (X s.last).output j)
    (fun j hj => mul_nonneg (he _ (Track.mem_low.mp hj).1)
      ((hx.valid _ hx.good.last_mem).right j)) (Track.mem_low.mpr ⟨hi,ht⟩)

variable [Fintype K] [DecidableEq O]

theorem Runs.initial_nonneg (hx : Runs X G s U A b) (P : Finset O) (E : ℕ) :
    0 ≤ X.initial G s U P E :=
  add_nonneg (hx.start_nonneg P) (add_nonneg (hx.load_nonneg E)
    (hx.regular.sub (inside.refl s) sdiff_subset).sum_nonneg)

theorem Runs.without_nonneg (hx : Runs X G s U A b) (P : Finset O) (E : ℕ) :
    0 ≤ X.bill G s (U \ P) E :=
  add_nonneg (hx.load_nonneg E) (hx.regular.sub (inside.refl s) sdiff_subset).sum_nonneg

theorem Limits.low (h : Limits A m C) (hh : HighBelow d I J K O A m C U.card)
    (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U) (hb : b ≤ m)
    (ha : X.above s P 1) (ht : m ≤ T) (he : (X.low P T s.last).Nonempty) :
    X.lowOut s P T ≤ X.cost s + C^2*T*X.initial G s U P A.precision := by
  have ht' := h.mpos.trans_le ht
  have ha' : X.above s P (-T) := fun i hi => le_trans (by linarith) (ha i hi)
  have h₁ := price_threshold X G s U P A b m C T hx hn hp hh h.expense hb ht h.pos.le ha' he
  have h₂ := hx.low_upper (T:=T) (P:=P) ht'.le (fun _ hi => (Track.mem_low.mp hi).2)
  have h₃ : X.start s (P \ X.low P T s.lo) ≤ X.start s P :=
    stock_mono sdiff_subset (hx.valid _ hx.good.lo_mem).left
  have h₄ := mul_le_mul_of_nonneg_right h.spare
    (mul_nonneg ht'.le (hx.initial_nonneg P A.precision))
  unfold Track.initial at h₄ ⊢
  linarith only [h₁,h₂,h₄,mul_le_mul_of_nonneg_left h₃ (mul_nonneg ht'.le h.pos.le)]

end VASS.Ordinary.Travel.Pricing
