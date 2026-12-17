import Proofs.Upper.PriceRounds.Stage

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

theorem price_rounds : PriceRounds := by
  intro d I J K O _ _ _ _ _ X G H s r U V A n m b δ hrd hx hr hg hh hn hv ho hb hδ hd
  obtain ⟨S,hs,hrd⟩ := hrd.head
  obtain ⟨D,hl⟩ := hs.level
  let θ := ((A.expense:ℝ)+1)*δ
  have ht : δ ≤ θ := le_mul_of_one_le_left hd.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have he : b + A.expense * δ ≤ θ := by unfold θ; linarith only [hδ]
  have hy := hh.runs (hx.sub hr hg)
  obtain ⟨F,hf,hq,hb'⟩ := hy.reduce hn hv hh.calm ho hl hb hd.le ht he (hd.trans_le ht)
  have hθ : A.factor S * θ + δ ≤ m * δ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs.rate hd.le)
    simp only [θ,Data.rateFactor]
    push_cast
    exact le_of_eq (by ring)
  refine ⟨S,F,hrd,hf,hb'.trans (add_le_add ?_ ?_),fun t ht P hu =>
    hf.rank hx hr hh.refines t P ((hq t ht).mono hu hθ)⟩
  · exact mul_le_mul_of_nonneg_right hs.charge (hy.charge_nonneg hv _)
  exact div_le_div₀ (mul_nonneg (by norm_num) (le_max_right _ _))
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) hd ht

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem Rounds.ordinary (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A) (hx : Runs X G s U A b)
    (hr : r.inside s) (hg : r.good) (hh : Division X G H r U δ) (hn : H.Nested r U)
    (hb : 0 ≤ b) (hδ : b ≤ δ) (hd : 0 < δ) :
    ∃ S F, Rounds d (Fintype.card I) (Fintype.card J) m n (A.next S) ∧
      Reduced X H r U A S b F ∧
      (X.refine F).bill H r U A.precision ≤
        m * X.bill H r U A.precision + 2*max (X.cost r) 0 / δ ∧
      ∀ t ∈ r.times, ∀ P ⊆ U,
        ¬ Close X G s U P t (m*δ) → (X.refine F).rank H r U P t < X.rank G s U P t := by
  have ho : H.fixed r (U \ U) (fun t => (X t).price) := by simp [Layout.fixed]
  obtain ⟨S,F,h',hf,hb',hk⟩ := price_rounds X G H s r U U A n m b δ hrd hx hr hg hh hn
    Subset.rfl ho hb hδ hd
  rw [hf.runs.charge_self,(hh.runs (hx.sub hr hg)).charge_self] at hb'
  exact ⟨S,F,h',hf,hb',fun t ht P hp => (hk t ht P hp).2⟩

theorem Rounds.fixed (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A) (hx : Runs X G s U A b)
    (hn : G.Nested s U) (he : G.fixed s U (fun t => (X t).price)) (hb : 0 ≤ b) :
    -X.cost s ≤ m*b*X.bill G s U A.precision := by
  obtain ⟨S,hs,_⟩ := hrd.head
  obtain ⟨D,hl⟩ := hs.level
  have ho : G.fixed s (U \ U) (fun t => (X t).price) := by simp [Layout.fixed]
  have h := hx.loss_at hn Subset.rfl he.calm ho hl hb le_rfl hb (by simp)
  rw [hx.charge_self] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.charge hb)
    (hx.bill_nonneg _))

end VASS.Ordinary.Travel.Pricing
