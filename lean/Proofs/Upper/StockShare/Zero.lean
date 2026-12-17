import Proofs.Upper.StockShare.Distance
import Proofs.Upper.StockCredit.Balance

/-! When the stock already lies in the tested projection, every subset
has zero distance. No positive credit or donor share is then needed. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {c b : Stock d} {f g s t a m u' v' p' q' r' : List (Stock d)}
    {α β : ℝ}
variable {I : Type} {A : I → Allowance d →ₗ[ℝ] ℝ}
    {a₀ a₁ a₂ : Allowance d} {σ ξ η ρ γ : ℝ}

theorem Represents.empty_share (h : Represents H R x) (hr : R ⊆ D)
    (A : I → Allowance d →ₗ[ℝ] ℝ) (v : Allowance d) :
    Share H D R A x v 0 0 1 1 := by
  refine ⟨hr,le_rfl,⟨zero_lt_one,le_rfl⟩,⟨zero_lt_one,le_rfl⟩,?_,?_⟩
  · intro T ht hp
    exact (hp.ne' (h.subset ht).zero).elim
  intro T ht hp
  exact (hp.ne' (h.subset ht).zero).elim

theorem zero_move (ht : travel Finset.univ u ≤ 0) : u.sum = 0 ∧ expense u = 0 := by
  have h₀ : expense u = 0 := by
    apply le_antisymm _ (expense_nonneg u)
    intro i
    exact (le_travel (Finset.mem_univ i) u).trans ht
  refine ⟨?_,h₀⟩
  funext i
  have ha := abs_sum u i
  rw [h₀,Pi.zero_apply] at ha
  exact abs_nonpos_iff.mp ha

theorem Receipt.cancel_zero (h : Receipt H D R p q f g u v)
    (hcost : travel Finset.univ u + travel Finset.univ v ≤ 0)
    (hs : Supported D H) : Preserves p q := by
  have hu : travel Finset.univ u ≤ 0 :=
    (le_add_of_nonneg_right (travel_nonneg Finset.univ v)).trans hcost
  have hv : travel Finset.univ v ≤ 0 :=
    (le_add_of_nonneg_left (travel_nonneg Finset.univ u)).trans hcost
  obtain ⟨hu₁,hu₂⟩ := zero_move hu
  obtain ⟨hv₁,hv₂⟩ := zero_move hv
  have hf := h.free.identical hs
  have hb := h.balance
  simp only [Preserves,List.sum_append,expense_append,hf,hu₁,hu₂,hv₁,hv₂,add_zero] at hb
  exact ⟨add_right_cancel hb.1,fun i => le_of_add_le_add_right (hb.2 i)⟩

theorem zero_share : ZeroShare := by
  intro d I H D R A x v hr he
  exact ⟨(Represents.full he x).empty_share hr A v,fun _ _ _ _ _ _ h => h.cancel_zero⟩

end VASS.Ordinary.Raw.Terminal.Redemption
