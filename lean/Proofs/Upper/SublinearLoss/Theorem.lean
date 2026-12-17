import Proofs.Upper.SublinearLoss.Split

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}

variable [Fintype I] [Fintype J] [Fintype K] [Fintype O] [DecidableEq O]

namespace Loss

theorem induction_step (ih : Claim d I J K O m n) : Claim d I J K O m (n+1) := by
  intro X A G s U P R T hrd hx hn hc hp hu hi hr ht
  obtain ⟨q,x,h⟩ := scales hrd.large hr ht
  have hp' := hp.trans (G.roots_sub s U)
  have ha : (P.card:ℝ) ≤ m := by
    have hl : (P.card:ℝ) ≤ U.card := Nat.cast_le.mpr (card_le_card hp')
    linarith only [hl,hrd.card hx,Nat.cast_nonneg (α:=ℝ) U.card]
  obtain ⟨g,hg,hc'⟩ := hx.toFollows.grid hx.good hp (hc.sub (inside.refl s) hp')
    (h.xpos.trans_le h.xx)
  refine finish_sum h hx (parts_divide s g) (hg.trans (h.coarse_grid ha)) ?_
  intro r hr
  exact split ih h hrd hx hn hc hp hu hi (mem_parts.mp hr).2.1 (mem_parts.mp hr).1 (hc' r hr)

theorem tree (m : ℝ) (n : ℕ) : Claim d I J K O m n := by
  induction n with
  | zero =>
    intro X A G s U P R T _ _ _ _ _ _ hi
    exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih => exact induction_step ih

end Loss

theorem sublinear_loss : SublinearLoss := by
  intro d I J K O _ _ _ _ _ X G s U A m R T hrd hx hn hc hr ht
  exact Loss.Claim.forest (Loss.tree m (Loss.steps A.width)) hrd hx hn hc
    (fun _ h₁ h₂ => Loss.index_le (hx.sub h₁ h₂)) hr ht

theorem variation_loss : VariationLoss := by
  intro d I J K O _ _ _ _ _ X G s U A m b R T hrd hx hc hb hr ht
  have hm := hrd.pos
  have h₁ := hm.trans_le hr
  have h₂ := le_trans (by norm_num : (1:ℝ) ≤ 100) hrd.large
  have h₃ := le_mul_of_one_le_right hm.le (h₂.trans hr)
  have h₄ : 0 ≤ T := (pow_nonneg (mul_nonneg hm.le h₁.le) _).trans ht
  have hg := (hx.weaken hb).refines (G.nest_refines s U) rfl
  have hl := sublinear_loss X (G.nest U) s U A m (m*R) T hrd hg
    hx.regular.nest_ordered.nested (hc.refines (G.nest_refines s U)) h₃ ht
  have hf : X.bill (G.nest U) s U A.precision ≤ m * X.bill G s U A.precision := by
    rw [Track.bill,Track.bill,mul_add]
    exact add_le_add (le_mul_of_one_le_left (hx.load_nonneg _) h₂)
      ((hx.regular.nest_sum hx.good).trans
        (mul_le_mul_of_nonneg_right (hrd.card hx) hx.regular.sum_nonneg))
  exact hl.trans ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq
    (by field_simp))

end VASS.Ordinary.Travel.Pricing
