import Statements.PriceGauge
import Proofs.Upper.SlowSite.Theorem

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

theorem approx_step {p : ℝ → Prop} (hp : ∀ {x y}, p x → x ≤ y → p y)
    (he : ∃ x, p x) (hL : 0 < L₀) :
    ∃ x, L₀ ≤ x ∧ p x ∧ (L₀ < x → ¬p (x/2)) := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨n,hn⟩ := exists_nat_gt (x/L₀)
  let q : ℕ → Prop := fun i => p (((i:ℝ)+1)*L₀)
  have hq : ∃ j, q j := ⟨n,hp hx (by
    linarith only [(div_lt_iff₀ hL).mp hn,hL])⟩
  have h' := Nat.find_spec hq
  refine ⟨_,?_,h',?_⟩
  · exact le_mul_of_one_le_left hL.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  intro hl hc
  have hn' : 0 < Nat.find hq := by
    by_contra! he'
    rw [Nat.eq_zero_of_le_zero he'] at hl
    simp at hl
  refine Nat.find_min hq (Nat.sub_lt hn' (by decide : 0 < 1)) (hp hc ?_)
  rw [Nat.cast_sub hn',Nat.cast_one]
  have h₀ : (1:ℝ) ≤ Nat.find hq := by exact_mod_cast hn'
  linarith only [mul_le_mul_of_nonneg_right h₀ hL.le]

variable [Fintype I] [Fintype O]

theorem Track.close_some (X : Track d I J K O) (G : Layout O) (s : Span)
    (U P : Finset O) (t : ℕ) : ∃ x, Close X G s U P t x := by
  refine ⟨∑ i ∈ P, |(X t).price i|,0,Admissible.zero X G s U,?_⟩
  intro i hi
  simp only [Pi.zero_apply,sub_zero]
  exact single_le_sum (f:=fun j => |(X t).price j|) (fun j _ => abs_nonneg _) hi

theorem price_gauge : PriceGauge := by
  intro d I J K O _ _ X G s U P L₀ hL
  have h (t : ℕ) := approx_step (fun hx h => Close.mono hx Subset.rfl h)
    (X.close_some G s U P t) hL
  choose φ h₁ h₂ h₃ using h
  exact ⟨φ,fun t _ => h₁ t,fun t _ => h₂ t,fun t _ => h₃ t⟩

theorem Gauge.min (hg : Gauge X G s U P L₀ φ) (hr : r.inside s) (he : r.good) :
    ∃ t ∈ r.times, L₀ ≤ φ t ∧ Close X G s U P t (φ t) ∧ (∀ a ∈ r.times, φ t ≤ φ a) ∧
      (L₀ < φ t → ∀ a ∈ r.times, ¬ Close X G s U P a (φ t/2)) := by
  obtain ⟨t,ht,hl⟩ := exists_min_image r.times φ he.nonempty
  refine ⟨t,ht,hg.lower _ (hr.times ht),hg.near _ (hr.times ht),hl,?_⟩
  intro h a ha hc
  exact hg.far _ (hr.times ha) (h.trans_le (hl a ha))
    (hc.mono Subset.rfl (by linarith only [hl a ha]))

end VASS.Ordinary.Travel.Pricing
