import Statements.StockShare
import Proofs.Upper.OuterLetters.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Nominal stock distances at inherited cuts. A translated entrance can
differ by an arbitrary element of the projected space. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {c b : Stock d} {f g s t a m u' v' p' q' r' : List (Stock d)}
    {α β : ℝ}
variable {I : Type} {A : I → Allowance d →ₗ[ℝ] ℝ}
    {a₀ a₁ a₂ : Allowance d} {σ ξ η ρ γ : ℝ}

theorem Represents.subset (h : Represents H R x) (ht : T ⊆ R) : Represents H T x := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,fun i hi => he i (ht hi)⟩

theorem Represents.full (hr : rankOn H R = R.card) (x : Stock d) : Represents H R x := by
  obtain ⟨v,hv,he⟩ := (Outer.full_on_support (Outer.projected_support H R)).2 hr x
  refine ⟨v,hv,?_⟩
  intro i hi
  simpa only [mask_apply,if_pos hi] using congrFun he.symm i

theorem radii_nonempty (H : Space d) (T : Finset (Fin d)) (x : Stock d) :
    (radii H T x).Nonempty := by
  let a := ∑ i ∈ T, (x i - (0 : Stock d) i)^2
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : a ≤ (a+1)^2 := by linarith only [ha,sq_nonneg a]
  exact ⟨a+1,add_nonneg ha zero_le_one,0,H.zero_mem,h⟩

theorem gap_nonneg (H : Space d) (T : Finset (Fin d)) (x : Stock d) :
    0 ≤ gap H T x := le_csInf (radii_nonempty ..) fun _ h => h.1

theorem gap_le (h : α ∈ radii H T x) : gap H T x ≤ α :=
  csInf_le ⟨0,fun _ h => h.1⟩ h

theorem Represents.zero (h : Represents H R x) : gap H R x = 0 := by
  obtain ⟨v,hv,he⟩ := h
  apply le_antisymm _ (gap_nonneg ..)
  refine gap_le ⟨le_rfl,v,hv,?_⟩
  rw [Finset.sum_eq_zero (fun i hi => by rw [he i hi,sub_self]; simp)]
  exact sq_nonneg _

theorem move_radius (ha : α ∈ radii H T x) (hs : 0 ≤ σ)
    (hm : Represents H T (y-σ • x)) : σ*α ∈ radii H T y := by
  obtain ⟨hα,v,hv,h⟩ := ha
  obtain ⟨w,hw,he⟩ := hm
  refine ⟨mul_nonneg hs hα,σ • v + w,H.add_mem (H.smul_mem _ hv) hw,?_⟩
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg σ))
  rw [Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Pi.add_apply,← he i hi,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem gap_move_le (hs : 0 < σ) (hm : Represents H T (y-σ • x)) :
    gap H T y ≤ σ * gap H T x := by
  rw [mul_comm,← div_le_iff₀ hs]
  apply le_csInf (radii_nonempty ..)
  intro a ha
  rw [div_le_iff₀ hs,mul_comm]
  exact gap_le (move_radius ha hs.le hm)

theorem gap_move (hs : 0 < σ) (hm : Represents H T (y-σ • x)) :
    gap H T y = σ * gap H T x := by
  apply le_antisymm (gap_move_le hs hm)
  have h : Represents H T (x-σ⁻¹ • y) := by
    obtain ⟨w,hw,he⟩ := hm
    refine ⟨(-σ⁻¹) • w,H.smul_mem _ hw,?_⟩
    intro i hi
    rw [Pi.smul_apply,← he i hi,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply]
    simp only [smul_eq_mul]
    rw [neg_mul,mul_sub,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul,neg_sub]
  have hu := mul_le_mul_of_nonneg_left (gap_move_le (inv_pos.mpr hs) h) hs.le
  rwa [← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul] at hu

end VASS.Ordinary.Raw.Terminal.Redemption
