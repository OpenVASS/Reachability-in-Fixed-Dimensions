import Proofs.Upper.PieceBudget.Cost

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
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}

variable [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]

theorem Pieces.combine (h : Pieces X G s U P A m C B L₀ φ Λ n) :
    ∃ H, Division X G H s U 1 ∧
      H.sum s U ≤ L₀^3 * (B * (∑ j ∈ range n, X.basic G (Λ.piece j) U P A.precision)
        + X.cost s) := by
  let w := fun r => L₀^3 * (B * X.basic G r U P A.precision + X.cost r)
  have hw (r) (hr : r ∈ (range n).image Λ.piece) :
      ∃ H, Division X G H r U 1 ∧ H.sum r U ≤ w r := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    have hj' := mem_range.mp hj
    obtain ⟨H,hh,hb⟩ := h.localBound j hj' _ (inside.refl _) (Λ.valid _)
    rw [X.reset_bill (Λ.valid _) (h.roots hj')] at hb
    exact ⟨H,⟨hh.toBacks,hh.refines,hh.calm⟩,hb⟩
  obtain ⟨H,hh,hb⟩ := Division.combine h.greedy.divides hw
  rw [sum_image Λ.injective.injOn] at hb
  simp only [w,← mul_sum,sum_add_distrib,Track.cost,h.greedy.sum] at hb
  exact ⟨H,hh,hb⟩

theorem price_piece_budget : PieceBudget := by
  intro d I J K O _ _ _ _ _ X G s U P A m C B L₀ k₀ n φ h hrd hs hi hl hd hx hn hp hne hk hφ
  obtain ⟨Λ,N,ho⟩ := h.pieces hrd hs hi hl hd hx hn hp hne hk hφ
  exact ⟨Λ,N,ho,fun _ hj _ hr _ => ho.price hj hr,ho.combine⟩

end VASS.Ordinary.Travel.Pricing
