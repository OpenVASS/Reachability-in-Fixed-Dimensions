import Proofs.Upper.WindowRise.Either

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
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}
    {α β ω : ℝ} {u₂ n₀ j₀ j₃ : ℕ} {χ ψ : ℕ → ℝ}

namespace Margin

theorem seed (h : Margin A m C B L₀) (he : L₀ ≤ x) : x/C^3 ≤ x/C^2-1 := by
  have hc := h.pos
  have h₁ := (h.cpower (by decide : 3 ≤ 128)).trans he
  have h₂ := mul_le_mul_of_nonneg_right h.base (h.lpos.le.trans he)
  field_simp
  linarith only [h₁,h₂,(h.lpos.trans_le he)]

theorem grow (h : Margin A m C B L₀) (hp : C^20 ≤ (p:ℝ)) (he : L₀ ≤ x) :
    2*C^14*x ≤ (p:ℝ)*(x/C^3/C^2)-1 := by
  have hc := h.pos
  have hx := h.lone.trans he
  have h₀ := h.toLimits.gain hp (show 0 ≤ x/C^3 from div_nonneg
    (zero_le_one.trans hx) (by positivity))
  have h₁ : C^18 * (x/C^3) = C^15*x := by field_simp
  have h₂ : 1 ≤ C^14*x := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.one) hx
  linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_right h.base (zero_le_one.trans h₂)]

theorem finish (h : Margin A m C B L₀) (hp : C^20 ≤ (p:ℝ)) (he : L₀ ≤ x) :
    (C^32+1)*x ≤ (p:ℝ)*(2*C^14*x/C^2) := by
  have hc := h.pos
  have hx := h.lpos.trans_le he
  refine le_trans ?_ (h.toLimits.gain hp (by positivity))
  linarith only [le_mul_of_one_le_left hx.le (one_le_pow₀ (n:=32) h.one)]

end Margin

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

namespace Pieces

theorem seed (h : Pieces X G s U P A m C B L₀ φ Λ n) (ha : X.above s P (-1))
    (hz : ¬ PositiveShift X G s U P) (hj : l+1 < n)
    (he : L₀ ≤ x) (hf : ∀ a ∈ (Λ.more l).times, x ≤ φ a)
    (ht : t ∈ s.times) (ht' : Λ.time (l+1) ≤ t) : x/C^3 ≤ φ t := by
  obtain ⟨i,hi,h₁⟩ := h.low hz ht
  obtain ⟨a,ha',h₂⟩ := h.greedy.rise h.runs.toFollows h.root hj hi
  have h₃ := div_le_div_of_nonneg_right (hf a ha') (sq_nonneg C)
  have h₄ := h.lower ha (h.time (Nat.lt_of_succ_lt hj)) hi
  have h₅ := h.order (h.time hj) ht ht' hi
  linarith only [h₁,h₂,h₃,h₄,h₅,h.margin.seed he]

theorem grow (h : Pieces X G s U P A m C B L₀ φ Λ n) (ha : X.above s P (-1))
    (hz : ¬ PositiveShift X G s U P) (hp : C^20 ≤ (p:ℝ)) (hj : l+1+p < n)
    (he : L₀ ≤ x) (hf : ∀ a ∈ (Λ.more l).times, x ≤ φ a)
    (ht : t ∈ s.times) (ht' : Λ.time (l+1+p) ≤ t) : 2*C^14*x ≤ φ t := by
  obtain ⟨i,hi,h₁⟩ := h.low hz ht
  have hj' : l+1 < n := by omega
  have h₂ := h.many_after hj (fun _ ha' ht' => h.seed ha hz hj' he hf ha' ht') ht ht' hi
  have h₃ := h.lower ha (h.time hj') hi
  linarith only [h₁,h₂,h₃,h.margin.grow hp he]

end Pieces

end VASS.Ordinary.Travel.Pricing
