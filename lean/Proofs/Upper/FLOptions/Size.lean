import Proofs.Upper.FLOptions.Prepared

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Travel Travel.Pricing Retain

theorem query_sizes (d P D : ℕ) :
    1 ≤ querySize d P D ∧ d+1 ≤ querySize d P D ∧
    Fintype.card (Tests d P) ≤ querySize d P D := by
  simp only [Tests, Fintype.card_sum, Fintype.card_fin, querySize, pricedSize]
  omega

theorem size_witness {d : ℕ} {J K : Type} [Fintype K] (q : K → Query d J) :
    ∃ M, ∀ k, (q k).Small M := by
  classical
  let bound (k : K) := (q k).word.length + ∑ i : Fin d, (q k).base.stock i
  refine ⟨∑ k, bound k, fun k => ?_⟩
  have h : bound k ≤ ∑ j, bound j :=
    Finset.single_le_sum (f := bound) (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
  refine ⟨(Nat.le_add_right ..).trans h, fun i _ => ?_⟩
  have hi : (q k).base.stock i ≤ ∑ j : Fin d, (q k).base.stock j :=
    Finset.single_le_sum (f := (q k).base.stock) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  exact hi.trans ((Nat.le_add_left ..).trans h)

end VASS.Ordinary.Raw.Terminal.Redemption.FL
