import Proofs.Upper.StockShare.Distance
import Proofs.Upper.TestRedemption.Projection

/-! A share may be divided by any positive fraction. Scaling the nominal
assignment does not require a further reduction of this fraction. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {c b : Stock d} {f g s t a m u' v' p' q' r' : List (Stock d)}
    {α β : ℝ}
variable {I : Type} {A : I → Allowance d →ₗ[ℝ] ℝ}
    {a₀ a₁ a₂ : Allowance d} {σ ξ η ρ γ : ℝ}

theorem smaller_face (hs : 0 < σ) (hle : BelowRows A a₁ (σ • a₀))
    (hf : Face H A a₁ (σ*α) a₂) : Face H A a₀ α a₂ := by
  refine ⟨hf.1,hf.2.1,?_⟩
  intro i hi
  apply hf.2.2
  apply (hle i).trans_lt
  rw [map_smul,smul_eq_mul]
  exact mul_lt_mul_of_pos_left hi hs

theorem Share.restrict (h : Share H D R A x a₀ a₂ γ η ρ)
    (hu : U ⊆ R) (hr : rankOn H U = rankOn H R)
    (hs : 0 < σ) (hs' : σ ≤ 1) (ht : 0 < ξ) (ht' : ξ ≤ 1)
    (hm : Represents H U (y - σ • x)) (hle : BelowRows A a₁ (σ • a₀)) :
    Share H D U A y a₁ (ξ • a₂) (σ*γ) (ξ*η) (ξ*ρ) := by
  refine ⟨hu.trans h.subset,mul_nonneg hs.le h.credit,
    ⟨mul_pos ht h.size.1,mul_le_one₀ ht' h.size.1.le h.size.2⟩,
    ⟨mul_pos ht h.fraction.1,mul_le_one₀ ht' h.fraction.1.le h.fraction.2⟩,?_,?_⟩
  · intro T hT
    rw [gap_move hs (hm.subset hT)]
    intro hg i hi
    have hv := hi.trans (hle i)
    rw [map_smul,smul_eq_mul] at hv
    have h₀ := pos_of_mul_pos_right hg hs.le
    have ha := h.covers T (hT.trans hu) h₀ i (le_of_mul_le_mul_left hv hs)
    rw [map_smul,smul_eq_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply le_trans _ ha
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h₀.le hs') h.size.1.le
  intro T hT
  rw [gap_move hs (hm.subset hT)]
  intro hγ v w hv hw he
  apply h.determines T (hT.trans hu) (lt_of_mul_lt_mul_left hγ hs.le) v w
    (smaller_face hs hle hv) (smaller_face hs hle hw)
  exact (rank_iff hu).mp hr v.1 hv.1 w.1 hw.1 he

theorem inherit_share : InheritShare := by
  intro d I H D R U A x y v s w γ η ρ σ ξ h
  exact h.restrict

theorem Share.split_bound (h : Share H D R A x a₀ a₂ γ η ρ)
    (hs : σ ≤ 1) (ht : 0 ≤ ξ) :
    ξ*ρ * (σ*γ) ≤ ξ*(ρ*γ) := by
  rw [← mul_assoc ξ]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h.credit hs)
    (mul_nonneg ht h.fraction.1.le)

end VASS.Ordinary.Raw.Terminal.Redemption
