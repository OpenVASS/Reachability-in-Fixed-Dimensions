import Proofs.Upper.PathRank.Drop

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}
    {y w : O → ℝ} {m : ℕ}

theorem path_rank : PathRank := by
  intro d I J K O _ _ _ _ _ X G H s r U V A S D b δ
    hx hr hg hh hp hn hv hc ho hl hb hδ hd
  let θ := ((A.expense:ℝ)+1)*δ
  have ht : δ ≤ θ := le_mul_of_one_le_left hd.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have he : b + A.expense * δ ≤ θ := by unfold θ; linarith only [hδ]
  obtain ⟨F,hf,hq,hb'⟩ :=
    ((hx.sub hr hg).refines hh hp).reduce hn hv hc ho hl hb hd.le ht he (hd.trans_le ht)
  have hθ : A.factor S * θ + δ = A.rateFactor S * δ := by
    simp only [θ,Data.rateFactor]
    push_cast
    ring
  rw [hθ] at hq
  refine ⟨F,hf,hb'.trans (add_le_add le_rfl ?_),fun t ht P hu =>
    hf.rank hx hr hh t P ((hq t ht).mono hu le_rfl)⟩
  exact div_le_div₀ (mul_nonneg (by norm_num) (le_max_right _ _))
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hd ht

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem Runs.reduce_path (hx : Runs X G s U A b) (hr : r.inside s) (hg : r.good)
    (hh : H.Refines G r U) (hp : H.peak = G.peak) (hn : H.Nested r U)
    (hc : H.calm r U X.rate δ) (hl : A.level S d (Fintype.card I) (Fintype.card J) D)
    (hb : 0 ≤ b) (hδ : b ≤ δ) (hd : 0 < δ) (he : X.Rank G s U n)
    (hm : ∀ t ∈ r.times, ¬ Close X G s U U t (A.rateFactor S * δ)) :
    ∃ F, Reduced X H r U A S b F ∧
      (X.refine F).bill H r U A.precision ≤
        A.chargeFactor S * X.bill H r U A.precision + 2*max (X.cost r) 0 / δ ∧
      ∀ t ∈ r.times, (X.refine F).rank H r U U t < n := by
  have ho : H.fixed r (U \ U) (fun t => (X t).price) := by simp [Layout.fixed]
  obtain ⟨F,hf,hb',hk⟩ :=
    path_rank X G H s r U U A S D b δ hx hr hg hh hp hn Subset.rfl hc ho hl hb hδ hd
  rw [hf.runs.charge_self,((hx.sub hr hg).refines hh hp).charge_self] at hb'
  exact ⟨F,hf,hb',fun t ht =>
    ((hk t ht U Subset.rfl).2 (hm _ ht)).trans_le (he _ (hr.times ht))⟩

end VASS.Ordinary.Travel.Pricing
