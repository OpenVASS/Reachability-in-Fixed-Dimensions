import Proofs.Upper.SublinearLoss.Forest

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

namespace Loss

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem fine_piece (ih : Claim d I J K O m n) (h : Scale n m R T q x)
    (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1+1) A)
    (hx : Runs X G s U A m) (hc : G.calm s U X.rate T)
    (hp : P ⊆ G.roots s U) (hu : P.Nonempty) (hi : index X G s U P A.width < n+1)
    (hr : r.inside s) (hg : r.good) (hv : G.calm r P X.rate x)
    (he : ¬ Close X G s U P r.lo (m*x)) :
    -X.cost r ≤ T/q^16*q^7 * X.bill G s U A.precision := by
  have hq := h.qpos
  have ht := h.tpos
  have hf := hx.bill_nonneg A.precision
  by_cases h₀ : 0 ≤ X.cost r
  · exact (neg_nonpos.mpr h₀).trans (by positivity)
  have hs := hx.sub hr hg
  have hp' := hp.trans (Layout.roots_inside hr)
  have hpu := hp.trans (G.roots_sub s U)
  obtain ⟨H,hd,hN,hP,hb⟩ := hs.below hp' (hc.sub hr Subset.rfl) hv h.tpos.le h.xpos
  obtain ⟨S,F,h',hY,hb',hk⟩ :=
    hrd.ordinary hx hr hg hd hN h.mpos.le h.mx h.xpos
  have hl := hk _ hg.lo_mem P hpu he
  have he' : index (X.refine F) H r U P (A.next S).width < n :=
    lt_of_lt_of_le (lower hp (hr.times hg.lo_mem) hl) (Nat.le_of_lt_succ hi)
  have hv' : H.calm r U (X.refine F).rate T :=
    hd.calm.mono (h.xx.trans h.qt)
  have hY' := ih h' hY.runs hN hv' hP hu he' h.big_gain h.fine
  rw [max_eq_right (le_of_not_ge h₀),mul_zero,zero_div,add_zero] at hb'
  have hh : (X.refine F).bill H r U A.precision ≤ q^7 * X.bill G s U A.precision := by
    refine hb'.trans ((mul_le_mul_of_nonneg_left hb h.mpos.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul (h.refined (hrd.card hx)) (hx.bill_sub hr Subset.rfl _)
      (hs.bill_nonneg _) (by positivity)
  rw [mul_assoc]
  exact hY'.trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem high (ih : Claim d I J K O m n) (h : Scale n m R T q x)
    (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1+1) A)
    (hx : Runs X G s U A m) (hc : G.calm s U X.rate T)
    (hp : P ⊆ G.roots s U) (hu : P.Nonempty) (hi : index X G s U P A.width < n+1) (hr : r.inside s) (hg : r.good)
    (he : ∀ t ∈ r.times, ¬ Close X G s U P t (m*x)) :
    -X.cost r ≤ x * X.bill G s U A.precision := by
  have hq := h.qpos
  have ht := h.tpos
  have hf := hx.bill_nonneg A.precision
  have hu' := hp.trans (G.roots_sub s U)
  obtain ⟨g,hg',hc'⟩ := (hx.sub hr hg).toFollows.grid hg (hp.trans (Layout.roots_inside hr))
    (hc.sub hr hu') h.xpos
  have ha : (P.card:ℝ) ≤ m := by
    have hl : (P.card:ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card hu')
    linarith only [hl,hrd.card hx,Nat.cast_nonneg (α:=ℝ) U.card]
  have h₁ (v) (hv : v ∈ r.parts g) :
      -X.cost v ≤ T/q^16*q^7 * X.bill G s U A.precision := by
    obtain ⟨hvg,hvr,_⟩ := mem_parts.mp hv
    exact fine_piece ih h hrd hx hc hp hu hi (hvr.trans hr) hvg (hc' _ hv)
      (he _ (hvr.times hvg.lo_mem))
  have hh := sum_le_sum h₁
  rw [sum_neg_distrib,X.sum_cost (parts_divide ..),sum_const,nsmul_eq_mul] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right (hg'.trans (h.fine_grid ha))
    (by positivity)).trans_eq ?_)
  rw [← mul_assoc,h.high_price]

end Loss

end VASS.Ordinary.Travel.Pricing
