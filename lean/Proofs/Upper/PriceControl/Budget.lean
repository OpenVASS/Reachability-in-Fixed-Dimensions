import Proofs.Upper.PriceControl.Division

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
    {pick : ℕ → Span} {D₀ : Span → Layout O} {α β : ℝ}

variable [Fintype I] [Fintype K] [Fintype O]

namespace Budget

theorem loss (h : Budget X G s U E α β) (hb : 0 < β) : -X.cost s ≤ α*X.bill G s U E := by
  obtain ⟨H,he,hv⟩ := h
  have hp := nonneg_of_mul_nonneg_right (he.regular.sum_nonneg.trans hv) hb
  linarith only [hp]

theorem weak (h : Budget X G s U E α β) (hf : 0 ≤ X.bill G s U E)
    (hb : 0 < β) (hα : α ≤ x) (hβ : β ≤ y) : Budget X G s U E x y := by
  obtain ⟨H,he,hv⟩ := h
  have hp := nonneg_of_mul_nonneg_right (he.regular.sum_nonneg.trans hv) hb
  exact ⟨H,he,hv.trans (mul_le_mul hβ (add_le_add
    (mul_le_mul_of_nonneg_right hα hf) le_rfl) hp (hb.le.trans hβ))⟩

theorem make (hf : 0 ≤ X.bill G s U E) (hb : 0 ≤ β)
    (hl : -X.cost s ≤ x*X.bill G s U E) (ha : x+y ≤ α) (hx : 0 ≤ x)
    (he : ∃ H, Division X G H s U 1 ∧ H.sum s U ≤ β*(y*X.bill G s U E+max (X.cost s) 0)) :
    Budget X G s U E α β := by
  obtain ⟨H,hh,hs⟩ := he
  refine ⟨H,hh,hs.trans (mul_le_mul_of_nonneg_left ?_ hb)⟩
  rw [add_max]
  exact max_le (by linarith only [mul_le_mul_of_nonneg_right ha hf,mul_nonneg hx hf])
    (by linarith only [mul_le_mul_of_nonneg_right ha hf,hl])

theorem paste (hd : s.divides Q)
    (he : ∀ r ∈ Q, Budget X G r U E α β) :
    ∃ H, Division X G H s U 1 ∧
      H.sum s U ≤ β*(α*(∑ r ∈ Q, X.bill G r U E)+X.cost s) := by
  let w := fun r => β*(α*X.bill G r U E + X.cost r)
  obtain ⟨H,hh,hs⟩ := Division.combine (w:=w) hd he
  simp only [w,← mul_sum,sum_add_distrib,X.sum_cost hd] at hs
  exact ⟨H,hh,hs⟩

end Budget

namespace Control

theorem loss (h : Control X G s U E C) (hc : 0 < C) : -X.cost s ≤ C*X.bill G s U E := Budget.loss h hc

theorem weak (h : Control X G s U E C) (hx : Runs X G s U A b) (hc : 0 < C) (he : C ≤ B) :
    Control X G s U E B := Budget.weak h (hx.bill_nonneg _) hc he he

theorem subdivision (h : Control X G s U E C) (hc : 0 ≤ C) :
    ∃ H, Division X G H s U 1 ∧ H.sum s U ≤ C*(C*X.bill G s U E + max (X.cost s) 0) := by
  obtain ⟨H,hh,he⟩ := h
  exact ⟨H,hh,he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _)) hc)⟩

theorem paste (hd : s.divides Q) (hb : (∑ r ∈ Q, X.bill G r U E) = X.bill G s U E)
    (he : ∀ r ∈ Q, Control X G r U E C) : Control X G s U E C := by
  have h := Budget.paste (α:=C) (β:=C) hd he
  rw [hb] at h
  exact h

theorem forest (he : ∀ r ∈ s.parts (G.split U), Control X G r U E C) :
    Control X G s U E C := paste (parts_divide ..) (X.sum_bill G s U E) he

end Control

end VASS.Ordinary.Travel.Pricing
