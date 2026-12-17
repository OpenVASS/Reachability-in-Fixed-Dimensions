import Statements.LocalControl
import Proofs.Upper.LocalControl.Gauge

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

theorem Limits.weaken (h : Limits A m C) (he : C ≤ c) : Limits A m c :=
  { h with room := h.room.trans he }

theorem Limits.rank_bill (h : Limits A m C) (hf : 0 ≤ f) (hd : 1 ≤ δ) (hw : 0 ≤ w)
    (hb : w ≤ C * (f+max g 0)) (hy : y ≤ m*w+2*max g 0 / δ) :
    y ≤ C^3 * (f+max g 0) := by
  have hc := h.pos
  have hg := le_max_right g 0
  have h₁ := div_le_self (by positivity : 0 ≤ 2*max g 0) hd
  have h₂ := mul_le_mul h.room hb hw hc.le
  have h₃ := mul_le_mul_of_nonneg_right (h.add_pow (by decide : 2 < 3) (by decide : 1 < 3))
    (add_nonneg hf hg)
  linarith only [hy,h₁,h₂,h₃,mul_le_mul_of_nonneg_right h.base (add_nonneg hf hg),hf,hg]

theorem Limits.rank_estimate (h : Limits A m C) (hf : 0 ≤ f)
    (hb : y ≤ C^3*(f+max g 0)) (hl : -g ≤ C*y)
    (he : w ≤ C*(C*y+max g 0)) :
    -g ≤ C^5*f ∧ w ≤ C^6*(f+max g 0) := by
  have hc := h.pos
  constructor
  · rcases le_total g 0 with hg|hg
    · rw [max_eq_right hg,add_zero] at hb
      linarith only [hl,mul_le_mul_of_nonneg_left hb hc.le,
        mul_le_mul_of_nonneg_right (h.pow (by decide : 4 ≤ 5)) hf]
    exact (neg_nonpos.mpr hg).trans (by positivity)
  have hg := le_max_right g 0
  have h₁ := mul_le_mul_of_nonneg_right (h.add_pow (by decide : 5 < 6) (by decide : 1 < 6))
    (add_nonneg hf hg)
  linarith only [he,h₁,mul_le_mul_of_nonneg_left hb (sq_nonneg C),mul_nonneg hc.le hf]

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem LowerRank.weak (hl : LowerRank d I J K O A m C N k₀ n) (hc : 0 < C) (he : C ≤ c) :
    LowerRank d I J K O A m c N k₀ n :=
  fun hrd hu hx hn hk => (hl hrd hu hx hn hk).weak hx hc he

theorem Limits.pass (h : Limits A m C) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hl : LowerRank d I J K O A m C U.card k₀ n) (hx : Runs X G s U A 1) (hk : X.Rank G s U k₀)
    (hr : r.inside s) (hy₀ : Runs X G₀ r U A 1) (he₀ : G₀.Refines G r U)
    (hd : 1 ≤ δ)
    (hh : Division X G₀ H r U δ) (hn : H.Nested r U)
    (hb : X.bill H r U A.precision ≤ C * (X.bill G₀ r U A.precision + max (X.cost r) 0))
    (he : ∀ t ∈ r.times, ¬ Close X G s U U t (m*δ)) :
    Control X G₀ r U A.precision (C^6) := by
  have hc := h.pos
  have hdiv : Division X G H r U δ := ⟨hh.toBacks,hh.refines.trans he₀,hh.calm⟩
  obtain ⟨S,F,h',hf,hb',hrank⟩ := hrd.ordinary hx hr hy₀.good hdiv hn zero_le_one hd
    (zero_lt_one.trans_le hd)
  have ht := hl h' rfl hf.runs hn (fun t ht => (hrank t ht U Subset.rfl (he t ht)).trans_le
    (hk t (hr.times ht)))
  have hf' := hy₀.bill_nonneg A.precision
  have hy := h.rank_bill hf' hd ((hh.runs hy₀).bill_nonneg _) hb hb'
  obtain ⟨H',hh',hhb⟩ := ht.subdivision hc.le
  obtain ⟨h₁,h₂⟩ := h.rank_estimate hf' hy (ht.loss hc) hhb
  have hd' : Division X H H' r U 1 :=
    ⟨⟨hh'.regular,hh'.left,hh'.right⟩,hh'.refines,hh'.calm⟩
  exact Budget.make (y:=1) hf' (by positivity) h₁
    (by simpa using h.add_pow (by decide : 5 < 6) (by decide : 0 < 6)) (by positivity)
    ⟨_,hd'.trans hh,by simpa only [one_mul] using h₂⟩

end VASS.Ordinary.Travel.Pricing
