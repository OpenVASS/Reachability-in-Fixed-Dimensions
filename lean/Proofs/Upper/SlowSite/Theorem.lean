import Proofs.Upper.SlowSite.Restore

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

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Limits.slow_site (h : Limits A m C) (hl : Through d I J K O A C (U \ P).card)
    (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U)
    (hd : 0 < δ) (he : δ ≤ x) (hs : x ≤ C^2*δ) (hb : b ≤ x) (ht : t ∈ s.times)
    (hc : G.calm s P X.rate δ) (hq : Close X G s U P t x) :
    ∃ H, Division X G H s U δ ∧ H.Nested s U ∧
      X.bill H s U A.precision ≤ C^10 * (X.bill G s U A.precision + max (X.cost s) 0/x) := by
  have hx' := hd.trans_le he
  have hu := hp.trans (G.roots_sub s U)
  obtain ⟨Y,hy⟩ := root_removal X G s U P A b δ x t hx hp hd.le hx'.le ht hc hq
  have hf := hx.bill_nonneg A.precision
  have hf' : Y.bill G s (U \ P) A.precision ≤ X.bill G s U A.precision :=
    add_le_add (hy.load _) (hx.regular.sum_le (inside.refl _) sdiff_subset)
  have hg := hy.cost.trans (mul_le_mul_of_nonneg_right
    (show 2*(δ+x) ≤ 4*x by linarith only [he]) hf)
  obtain ⟨_,H,hh,hn',_,hs',hb'⟩ := hy.restore h hl hx hn hp hd he hs hb hc hf' hg
  refine ⟨H,hh,hn',h.restore_bill hf hx' ?_ hb'⟩
  rw [Track.bill,Track.bill,← G.add_sum s hu,← H.add_sum s hu,hs']
  linarith only [(hx.regular.sub (inside.refl s) (sdiff_subset (t:=P))).sum_nonneg]

theorem Limits.constant_site (h : Limits A m C) (hl : Through d I J K O A C (U \ P).card)
    (hx : Runs X G s U A b) (hn : G.Nested s U) (hp : P ⊆ G.roots s U)
    (hd : 0 < δ) (he : δ ≤ x) (hs : x ≤ C^2*δ) (hb : b ≤ x) (ht : t ∈ s.times)
    (hc : G.calm s P X.rate δ) (hq : Close X G s U P t x)
    (ho : G.fixed s P (fun a => (X a).price)) :
    let V := U \ P
    let F := X.charge G s U V A.precision
    (-X.cost s) ≤ C^3*x*F ∧
    ∃ H, Division X G H s U δ ∧ H.Nested s U ∧ P ⊆ H.roots s U ∧
      X.charge H s U V A.precision ≤ C^10 * (F + max (X.cost s) 0/x) := by
  have hx' := hd.trans_le he
  have hu := hp.trans (G.roots_sub s U)
  obtain ⟨Y,hy⟩ := root_removal X G s U P A b δ x t hx hp hd.le hx'.le ht hc hq
  let f := X.charge G s U (U \ P) A.precision
  have hf : 0 ≤ f := hx.charge_nonneg sdiff_subset _
  have hf' : Y.bill G s (U \ P) A.precision ≤ f :=
    (le_add_of_nonneg_right (X.net_nonneg G s P)).trans_eq (hy.bill _)
  have hnet : X.net G s P ≤ f :=
    (le_add_of_nonneg_left (hy.runs.bill_nonneg _)).trans_eq (hy.bill _)
  have hg := (hy.fixed ho).trans (mul_le_mul
    (show x ≤ 4*x by linarith only [hx']) hnet (X.net_nonneg ..) (by positivity))
  obtain ⟨h₁,H,hh,hn',hp',_,hb'⟩ := hy.restore h hl hx hn hp hd he hs hb hc hf' hg
  refine ⟨h₁,H,hh,hn',hp',h.restore_bill hf hx' ?_ hb'⟩
  dsimp only [f]
  rw [Track.charge,Track.charge,Finset.sdiff_sdiff_eq_self hu,X.net_roots hx.good hp hp']
  linarith only [(hx.regular.sub (inside.refl s) (sdiff_subset (t:=P))).sum_nonneg]

theorem slow_site : SlowSite := by
  intro d I J K O _ _ _ _ X G s U P A b m C x δ t h hl hx hn hp hd he hs hb ht hc hq
  exact ⟨h.slow_site hl hx hn hp hd he hs hb ht hc hq,
    h.constant_site hl hx hn hp hd he hs hb ht hc hq⟩

end VASS.Ordinary.Travel.Pricing
