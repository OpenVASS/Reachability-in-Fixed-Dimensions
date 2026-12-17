import Proofs.Upper.LocalControl.Cutoff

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

theorem Slow.sub (he : Slow X s P C φ) (hr : r.inside s) : Slow X r P C φ := by
  obtain ⟨i,hi,h⟩ := he
  exact ⟨i,hi,fun _ ha _ hj _ ht => h _ (hr.times ha) _ (hr.times hj) _ (hr.times ht)⟩

theorem Gauge.reset [Fintype I] [Fintype O] [DecidableEq O]
    (hg : Gauge X G s U P L₀ φ) (W : Finset O) (w : ℝ) :
    Gauge X (G.reset W w) s U P L₀ φ :=
  ⟨hg.lower,hg.near,hg.far⟩

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

theorem Margin.slow (h : Margin A m C B L₀) (hrd : Rounds d (Fintype.card I) (Fintype.card J) m (n+1) A)
    (hs : Loss.steps A.width ≤ n) (hi : Through d I J K O A C (U.card-1))
    (hl : LowerRank d I J K O A m C U.card k₀ n) (hx : Runs X G s U A 1)
    (hp : P ⊆ G.roots s U) (hk : X.Rank G s U k₀) (hφ : Gauge X G s U P L₀ φ)
    (hr : r.inside s) (hy : Runs X G₀ r U A 1) (hn : G₀.Nested r U) (he₀ : G₀.Refines G r U)
    (hp₀ : P ⊆ G₀.roots r U) (he : Slow X r P C φ) :
    Budget X G₀ r U A.precision B (L₀^3) := by
  obtain ⟨i,hi',hw⟩ := he
  obtain ⟨t,ht,hL,hclose,_,hfar⟩ := hφ.min hr hy.good
  have hp' : ({i} : Finset O) ⊆ G₀.roots r U :=
    singleton_subset_iff.mpr (hp₀ hi')
  have hv : ({i} : Finset O) ⊆ P := singleton_subset_iff.mpr hi'
  have hu : (U \ {i}).card ≤ U.card - 1 := by
    have h' := card_sdiff_add_card_eq_card (hp'.trans (G₀.roots_sub r U))
    rw [card_singleton] at h'
    omega
  have hc : G₀.calm r {i} X.rate (φ t/C^2) := by
    intro j hj a ha u hud _
    rw [mem_singleton.mp hj]
    exact hw a ha u hud t ht
  obtain ⟨hd,he,hs',_⟩ := h.ratio hL
  obtain ⟨z,hz,he'⟩ := (hclose.mono hv le_rfl).sub hr
  obtain ⟨H,hh,hn',hb⟩ := h.toLimits.slow_site (hi.less hu) hy hn hp' (zero_lt_one.trans_le hd) he hs' (h.lone.trans hL) ht hc
    ⟨z,hz.refines he₀,he'⟩
  rcases hL.eq_or_lt with ht'|ht'
  · rw [← ht'] at hh hb
    exact h.at_cutoff hrd hs hy hh hb
  exact h.above_cutoff hrd hl hx hk hr hy he₀ hL hh hn' hb (fun j hj hc' =>
    hfar ht' j hj (hc'.mono (hp.trans (G.roots_sub s U)) le_rfl))

theorem local_control : LocalControl := by
  intro d I J K O _ _ _ _ _ X G s r U P A m C B L₀ k₀ n φ h hrd hs hi hl hx hn hp hk hφ hr hg he
  exact h.slow hrd hs hi hl hx hp hk hφ hr (hx.sub hr hg)
    (hn.sub hr Subset.rfl) (Layout.Refines.refl G r U) (hp.trans (Layout.roots_inside hr)) he

end VASS.Ordinary.Travel.Pricing
