import Proofs.Upper.GeneralStart.Refine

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

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem Margin.general (h : Margin A m C B L₀) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hs : Loss.steps A.width ≤ n) (hi : Through d I J K O A C (U.card-1))
    (hh : HighBelow d I J K O A m C U.card)
    (hl : LowerRank d I J K O A m C U.card k₀ n) (hd : LowerDepth d I J K O A C U.card k₀ (U \ P).card)
    (hx : Runs X G s U A 1) (hn : G.Nested s U)
    (hp : P ⊆ G.roots s U) (hne : P.Nonempty) (hk : X.Rank G s U k₀) :
    Control X G s U A.precision (L₀^200) := by
  have hc := h.pos
  have hL := h.lpos
  have h' := h.toLimits.weaken h.c_le
  obtain ⟨φ,hφ⟩ := price_gauge X G s U P (C^2) (by positivity)
  obtain ⟨t,ht,he,hclose,_,hfar⟩ := hφ.min (inside.refl s) hx.good
  obtain ⟨h₁,H,hh₁,hb₁⟩ := h.centered hrd hs hi hh hl hd hx hn hp hne hk ht hclose
    ((one_le_pow₀ h.one).trans he)
  obtain ⟨H',hh₂,hn',hb₂⟩ := h.refine hx he hh₁ hb₁
  rcases he.eq_or_lt with he|he
  · rw [← he,div_self (by positivity : C^2 ≠ 0)] at hh₂
    have h₂ : φ t*L₀^12 ≤ L₀^32 := by
      rw [← he]
      exact (mul_le_mul_of_nonneg_right (h.cpower (by decide : 2 ≤ 128))
        (by positivity : 0 ≤ L₀^12)).trans ((pow_succ' _ _).ge.trans (h'.pow (by decide)))
    refine Control.of_bounds hx (by positivity : 0 < L₀^32) ?_
      (h₁.trans (mul_le_mul_of_nonneg_right h₂ (hx.bill_nonneg _))) ⟨H',hh₂,?_⟩
    · simpa using h'.add_pow (by decide : 32 < 200) (by decide : 0 < 200)
    exact (le_add_of_nonneg_left (hx.load_nonneg _)).trans hb₂
  have hC := h.c_le.trans (h.lpow (by decide : 1 ≤ 32))
  have hr := h.step_ratio he.le
  have hu := (h.toLimits.weaken hC).pass hrd (hl.weak h.pos hC)
    hx hk (inside.refl s) hx (Layout.Refines.refl G s U) hr.1 hh₂ hn' hb₂
    (fun a ha ha' => hfar he a ha (ha'.mono (hp.trans (G.roots_sub s U)) hr.2.2.2))
  rw [← pow_mul] at hu
  exact hu.weak hx (by positivity) (h'.pow (by decide))

theorem general_start : GeneralStart := by
  intro d I J K O _ _ _ _ _ X G s U P A m C B L₀ k₀ n h
  exact h.general

end VASS.Ordinary.Travel.Pricing
