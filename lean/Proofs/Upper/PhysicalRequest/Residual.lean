import Proofs.Upper.PhysicalRequest.Forward

/-! The total residual on the tested projection is measured by the two
old endpoints and the variation of the retained list. This estimate
bounds the magnitude of the sum, allowing cancellations between visits. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t : List (Stock d)}
    {C : Visit d P} {cs ds : List (Visit d P)} {α : ℝ}

theorem residual_mass (hp : Ledger.Paid T x p) (he : Preserves p (q++r)) :
    mass T (variation r.sum) ≤ mass T x + mass T (x+p.sum) + travel Finset.univ q := by
  have hv : mass T (expense q) ≤ travel Finset.univ q :=
    mass_mono (Finset.subset_univ _) (fun i _ => expense_nonneg q i)
  apply le_trans _ (add_le_add le_rfl hv)
  rw [← mass_add,← mass_add]
  apply mass_le
  intro i hi
  have hx := hp.start hi
  have hy := hp.finish hi
  have hf := congrFun he.1 i
  rw [Pi.add_apply] at hy
  rw [List.sum_append,Pi.add_apply] at hf
  rw [variation,Pi.add_apply,Pi.add_apply,Pi.add_apply]
  obtain ⟨hl,hu⟩ := abs_le.mp (abs_sum q i)
  exact abs_le.mpr ⟨by linarith only [hf,hy,hu],by linarith only [hf,hx,hl]⟩

theorem Changes.physical_bound (h : Changes R cs ds r)
    (hp : Ledger.Paid T x (moves cs)) (hx : mass T x ≤ α)
    (hy : mass T (x+(moves cs).sum) ≤ α)
    (ht : travel Finset.univ (moves ds) ≤ K * α) :
    mass T (variation r.sum) ≤ (2+(K:ℝ))*α := by
  linarith only [residual_mass hp h.account,hx,hy,ht]

end VASS.Ordinary.Raw.Terminal.Retain
