import Statements.SidePayment
import Proofs.Upper.PhysicalRetention.Theorem
import Proofs.Upper.StockService.Targets

/-! Bound the retained projection of a residual by the original
entrance mass and the new total physical variation. This argument
does not use any bound on the old movements outside the projection. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer

variable {d P n K L a b i j h N B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {H : Space d} {D S R : Finset (Fin d)} {I : Letter d P} {C : Visit d P}
    {x y z w v : Stock d} {p q u r s t m g f : List (Stock d)}
    {cs ds es us vs bs : List (Visit d P)} {Ω : Finset (Letter d P)} {α β δ ε : ℝ}

theorem small_residual (hx : mass S x ≤ α) (hy : mass S (x+p.sum) ≤ α)
    (hp : Ledger.Paid S x p) (hz : ∀ i ∈ S, (p.sum-q.sum) i ≤ 0)
    (hv : 16 * travel Finset.univ q ≤ K * mass S (x+p.sum)) :
    travel Finset.univ q ≤ K*α ∧ mass S (variation (p.sum-q.sum)) ≤ (K+2:ℝ)*α := by
  have ha := (mass_nonneg (fun _ hi => hp.start hi)).trans hx
  have hb : travel Finset.univ q ≤ K*α :=
    (show travel Finset.univ q ≤ 16 * travel Finset.univ q from
      by linarith only [travel_nonneg Finset.univ q]).trans
      (hv.trans (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)))
  refine ⟨hb,?_⟩
  have hc : mass S (variation (p.sum-q.sum)) ≤ mass S (x+expense q) := by
    apply mass_le
    intro i hi
    have he := hp.finish hi
    rw [variation,abs_of_nonpos (hz i hi),Pi.sub_apply,Pi.add_apply]
    rw [Pi.add_apply] at he
    linarith only [he,(abs_le.mp (abs_sum q i)).2]
  have hd : mass S (expense q) ≤ K*α :=
    (mass_mono (Finset.subset_univ _) (fun i _ => expense_nonneg q i)).trans hb
  rw [mass_add] at hc
  linarith only [hc,hx,hd,ha]

theorem split_fee (h : OneSign H D S B) (hz : z ∈ H)
    (hm : mass S (variation z) ≤ (K+2:ℝ)*α) :
    let E := (sideFee K B : ℝ) * α
    K*α ≤ E ∧ ((∀ i ∈ D \ S, |z i| - z i ≤ 2*(E-K*α)) ∨
      (∀ i ∈ D \ S, |z i| + z i ≤ 2*(E-K*α))) := by
  dsimp only
  have h₀ : (B:ℝ) * mass S (variation z) ≤ sideFee K B * α - K*α := by
    apply (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg B)).trans
    simp only [sideFee,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  have hf := (mul_nonneg (Nat.cast_nonneg B)
    (mass_nonneg (T := S) (x := variation z) (fun _ _ => abs_nonneg _))).trans h₀
  refine ⟨sub_nonneg.mp hf,?_⟩
  rcases h z hz with hp|hn
  · left
    intro i hi
    rcases le_total 0 (z i) with hh|hh
    · rw [abs_of_nonneg hh]
      linarith only [hf]
    rw [abs_of_nonpos hh]
    linarith only [hp i hi,h₀]
  right
  intro i hi
  rcases le_total 0 (z i) with hh|hh
  · rw [abs_of_nonneg hh]
    linarith only [hn i hi,h₀]
  rw [abs_of_nonpos hh]
  linarith only [hf]

theorem append_zero (q : List (Stock d)) : Preserves q (q++[0]) := by
  refine ⟨by simp,?_⟩
  intro i
  simp [expense_cons,variation]

end VASS.Ordinary.Raw.Terminal.Redemption
