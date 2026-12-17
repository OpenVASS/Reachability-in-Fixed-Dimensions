import Statements.GeneralStart
import Proofs.Upper.StockSum.Theorem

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

theorem Span.two (hl : s.lo < t) (ht : t < s.hi) :
    s.divides {⟨s.lo,t⟩,⟨t,s.hi⟩} := by
  constructor
  · intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact ⟨hl,le_rfl,ht.le⟩
    exact ⟨ht,hl.le,le_rfl⟩
  intro a ha
  obtain ⟨ha,ha'⟩ := mem_times.mp ha
  rcases lt_or_ge a t with he|he
  · refine ⟨⟨s.lo,t⟩,⟨mem_insert_self ..,mem_times.mpr ⟨ha,he⟩⟩,?_⟩
    rintro r ⟨hr,hr'⟩
    simp only [mem_insert,mem_singleton] at hr
    exact hr.resolve_right (fun e => he.not_ge (mem_times.mp (e ▸ hr' :
      a ∈ (Span.mk t s.hi).times)).1)
  refine ⟨⟨t,s.hi⟩,⟨by simp,mem_times.mpr ⟨he,ha'⟩⟩,?_⟩
  rintro r ⟨hr,hr'⟩
  simp only [mem_insert,mem_singleton] at hr
  exact hr.resolve_left (fun e => he.not_gt (mem_times.mp (e ▸ hr' :
    a ∈ (Span.mk s.lo t).times)).2)

theorem Span.two_ne (hl : s.lo < t) : (Span.mk s.lo t) ≠ ⟨t,s.hi⟩ :=
  fun h => hl.ne (congrArg lo h)

variable [Fintype I] [Fintype K] [Fintype O]

theorem Control.join (hx : Runs X G s U A b) (hc : 2 ≤ C) (hl : s.lo < t) (ht : t < s.hi)
    (hp : Control X G ⟨s.lo,t⟩ U E C) (hq : Control X G ⟨t,s.hi⟩ U E C) :
    Control X G s U E (C^2) := by
  have hf : 0 < C := lt_of_lt_of_le (by norm_num) hc
  have he (r) (hr : r ∈ ({⟨s.lo,t⟩,⟨t,s.hi⟩} : Finset Span)) : Budget X G r U E C C := by
    simp only [mem_insert,mem_singleton] at hr
    exact hr.elim (fun e => e.symm ▸ hp) (fun e => e.symm ▸ hq)
  obtain ⟨H,hh,hs⟩ := Budget.paste (Span.two hl ht) he
  rw [sum_insert (mt mem_singleton.mp (two_ne hl)),sum_singleton] at hs
  have hp' := hx.bill_sub (r:=⟨s.lo,t⟩) ⟨le_rfl,ht.le⟩ Subset.rfl E
  have hq' := hx.bill_sub (r:=⟨t,s.hi⟩) ⟨hl.le,le_rfl⟩ Subset.rfl E
  have hy : Budget X G s U E (2*C) C := by
    refine ⟨H,hh,hs.trans (mul_le_mul_of_nonneg_left ?_ hf.le)⟩
    linarith only [mul_le_mul_of_nonneg_left hp' hf.le,mul_le_mul_of_nonneg_left hq' hf.le]
  exact hy.weak (hx.bill_nonneg _) hf (by nlinarith only [hc]) (by nlinarith only [hc])

end VASS.Ordinary.Travel.Pricing
