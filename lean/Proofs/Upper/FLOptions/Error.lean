import Proofs.Upper.FLOptions.Band
import Proofs.Upper.FLScaling.Weights
import Proofs.Upper.FLTransfer.Aggregate

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Finset Linear Linear.Ordered

theorem placed_error {d n A l r : ℕ} {W : Stretches d} {U : Finset (Fin d)}
    {X : Scaling n} {C δ : ℝ} {b : Fin d → ℝ}
    (g : Geometry W A b) (hav : Available W U l r) (h : X.Placement W U l r C)
    (p : ℕ → Stock d) (hp : Monotone p) (hδ : 0 ≤ δ)
    (hb : ∀ t, W.cuts l ≤ t → t < W.cuts r → ∀ j ∈ W.tests \ U,
      0 ≤ p t j - p (W.cuts l) j ∧ p t j - p (W.cuts l) j ≤ δ) :
    |∑ j ∈ W.tests \ U, ∑ t ∈ range n, X.weight t *
      ((p t j - p (W.cuts l) j) * (W.stock (t+1) j - W.stock t j))| ≤
      (d : ℝ) * W.count * (4 * A * δ) := by
  refine aggregate_bound n W.count _ W.stock p (p (W.cuts l)) X.weight A δ X.parts
    X.left X.right X.factor (Nat.cast_nonneg _) hδ h.count X.weighted_sum
    (fun i hi => (X.proper i hi).le) X.nonneg (fun _ _ j _ _ _ htu => hp htu j) ?_ ?_
  · intro i hi j hj t ht
    exact hb t ((h.inside i hi).1.trans (mem_Ico.mp ht).1)
      ((mem_Ico.mp ht).2.trans_le (h.inside i hi).2) j hj
  · intro i hi j hj t ht
    have hJ : j ∈ W.tests \ W.basis := mem_sdiff.mpr
      ⟨(mem_sdiff.mp hj).1, fun hmem => (mem_sdiff.mp hj).2 (hav.retains hmem)⟩
    have hc (u) (hl : X.left i ≤ u) (hr : u ≤ X.right i) :
        X.factor i * |W.stock u j - b j| ≤ (A : ℝ) := by
      calc
        _ ≤ X.factor i * (A * W.read W.basis u) :=
          mul_le_mul_of_nonneg_left (g.affine u j hJ) (X.nonneg i hi)
        _ = A * (X.factor i * W.read W.basis u) := mul_left_comm _ _ _
        _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) ((h.fits i hi).2.2 u hl hr).1
    have ht' := mem_Icc.mp ht
    calc
      _ ≤ X.factor i * (|W.stock t j - b j| + |W.stock (X.left i) j - b j|) := by
        apply mul_le_mul_of_nonneg_left _ (X.nonneg i hi)
        simpa only [abs_sub_comm (b j)] using abs_sub_le (W.stock t j) (b j) (W.stock (X.left i) j)
      _ ≤ _ := by
        rw [mul_add, two_mul]
        exact add_le_add (hc t ht'.1 ht'.2) (hc _ le_rfl (X.proper i hi).le)

end VASS.Ordinary.Raw.Terminal.Redemption.FL
