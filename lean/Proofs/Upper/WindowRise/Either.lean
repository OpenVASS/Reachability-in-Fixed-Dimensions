import Proofs.Upper.WindowRise.Increase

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

theorem Limits.gain (h : Limits A m C) (hp : C^20 ≤ (p:ℝ)) (hx : 0 ≤ x) :
    C^18 * x ≤ (p:ℝ)*(x/C^2) := by
  have hc := h.pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact le_of_eq (by ring)

theorem Limits.normal_rise (h : Limits A m C) (hp : C^20 ≤ (p:ℝ)) (hx : 0 ≤ x) :
    (C^10+1)*x ≤ (p:ℝ)*(x/C^2) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hx) (h.gain hp hx)
  simpa using h.add_pow (by decide : 10 < 18) (by decide : 0 < 18)

theorem Span.closed_inside (ha : a ∈ s.times) (ht : t ∈ s.times) :
    (Span.mk a (t+1)).inside s := ⟨(mem_times.mp ha).1,(mem_times.mp ht).2⟩

theorem Cuts.time_mem (Λ : Cuts) (hl : l ≤ a) (hu : a < j) :
    Λ.time a ∈ (Λ.band l j).times := mem_band.mpr ⟨Λ.sorted.monotone hl,Λ.sorted hu⟩

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Pieces.either (h : Pieces X G s U P A m C B L₀ φ Λ n) (hp : C^20 ≤ (p:ℝ)) (hj : j = l+p+p+2) (hn : j < n) :
    ∃ u : Span, u.inside (Λ.band l (j+1)) ∧ u.good ∧
      ∃ x, L₀ ≤ x ∧ Rise X u P (C^10) x ∧
        (Close X G u U P u.lo x ∨ Close X G u U P u.last x) := by
  let v := Λ.band l (j+1)
  have hv : v.inside s := h.greedy.band hn l
  obtain ⟨t,ht,hx,hc,hmin,_⟩ := h.gauge.min hv (Λ.good (by omega))
  have h₀ := h.margin.toLimits.normal_rise hp (h.margin.lpos.le.trans hx)
  rcases le_total t (Λ.time (l+p)) with he|he
  · have hh := closed_inside ht (Λ.time_mem (by omega : l ≤ l+p+p) (by omega : l+p+p < j+1))
    have ht' := he.trans (Λ.sorted.monotone (Nat.le_add_right (l+p) p))
    refine ⟨_,hh,Nat.lt_succ_of_le ht',_,hx,?_,Or.inl (hc.sub (hh.trans hv))⟩
    intro i hi
    have hm := h.many (by omega : l+p+p < n)
      (fun _ ha => hmin _ ((Λ.sub (by omega) (by omega)).times ha)) hi
    exact h₀.trans (hm.trans (sub_le_sub le_rfl
      (h.order (hv.times ht) (h.time (by omega)) he hi)))
  have hh := closed_inside (Λ.time_mem (le_rfl : l ≤ l) (by omega : l < j+1)) ht
  have ht' := (Λ.sorted.monotone (Nat.le_add_right l p)).trans he
  refine ⟨_,hh,Nat.lt_succ_of_le ht',_,hx,?_,Or.inr (hc.sub (hh.trans hv))⟩
  intro i hi
  have hm := h.many (by omega : l+p < n)
    (fun _ ha => hmin _ ((Λ.sub le_rfl (by omega)).times ha)) hi
  exact h₀.trans (hm.trans (sub_le_sub
    (h.order (h.time (by omega)) (hv.times ht) he hi) le_rfl))

end VASS.Ordinary.Travel.Pricing
