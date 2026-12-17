import Proofs.Upper.PriceReduction.Charge

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}

theorem price_reduction : PriceReduction := by
  intro d I J K O _ _ _ _ _ X G s U V A S D θ b δ hx hn hv hc ho hl hb hd hδ hθ
  obtain ⟨z,hz⟩ := hx.freeze hv hc ho hd
  obtain ⟨F,q,hq,hf,he⟩ := track_rows (X.move z) G s U A S D θ _ hz.runs hn hz.fixed hl
    (add_nonneg hb (mul_nonneg (Nat.cast_nonneg _) hd)) hθ
  refine ⟨F,hx.refine hf.valid hf.smaller,hz.represent hq hf,?_⟩
  exact hx.charge_bound hv hd hδ <|
    he.trans (mul_le_mul_of_nonneg_left (add_le_add hz.cost le_rfl) (by norm_num))

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem Runs.loss_at (hx : Runs X G s U A b) (hn : G.Nested s U)
    (hv : V ⊆ U) (hc : G.calm s U X.rate δ)
    (ho : G.fixed s (U \ V) (fun t => (X t).price)) (hl : A.level S d (Fintype.card I) (Fintype.card J) D)
    (hb : 0 ≤ b) (hd : 0 ≤ δ) (hδ : δ ≤ θ) (hθ : b + A.expense * δ ≤ θ) :
    -X.cost s ≤ (A.chargeFactor S*θ) * X.charge G s U V A.precision := by
  obtain ⟨_,hr,_,h⟩ :=
    price_reduction X G s U V A S D θ b δ hx hn hv hc ho hl hb hd hδ hθ
  have h₀ := mul_nonneg (hd.trans hδ) (hr.runs.charge_nonneg hv A.precision)
  have h₁ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (A.chargeFactor S)) (hd.trans hδ))
    (hx.charge_nonneg hv A.precision)
  linarith only [h,h₀,h₁]

theorem Runs.reduce (hx : Runs X G s U A b) (hn : G.Nested s U)
    (hv : V ⊆ U) (hc : G.calm s U X.rate δ)
    (ho : G.fixed s (U \ V) (fun t => (X t).price)) (hl : A.level S d (Fintype.card I) (Fintype.card J) D)
    (hb : 0 ≤ b) (hd : 0 ≤ δ) (hδ : δ ≤ θ) (hθ : b + A.expense * δ ≤ θ) (hp : 0 < θ) :
    ∃ F, Reduced X G s U A S b F ∧
      (∀ t ∈ s.times, Close (X.refine F) G s U U t (A.factor S*θ+δ)) ∧
      (X.refine F).charge G s U V A.precision ≤
        A.chargeFactor S * X.charge G s U V A.precision + 2*X.cost s / θ := by
  obtain ⟨F,hr,⟨w,hw,he⟩,h⟩ :=
    price_reduction X G s U V A S D θ b δ hx hn hv hc ho hl hb hd hδ hθ
  refine ⟨F,hr,fun t ht => ⟨w,hw,fun i _ => he t ht i⟩,?_⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  linarith only [h]

end VASS.Ordinary.Travel.Pricing
