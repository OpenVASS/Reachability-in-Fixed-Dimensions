import Proofs.Upper.SharedVisit.Budget

/-! All pieces use the same original visit. Proportional grants add to at most
one copy, and the unused fraction remains in the original letter cone. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q f g u v r s t : List (Stock d)} {α β δ ε : ℝ}

theorem add_grants (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hu : Budget I (scaled α p) u) (hv : Budget I (scaled β p) v) :
    Budget I (scaled (α+β) p) (u++v) :=
  change_budget (split_allowance hα hβ p) (combine_budgets hu hv)

theorem empty_grant (I : Letter d P) (p : List (Stock d)) :
    Budget I (scaled 0 p) [] := by
  apply unused_budget
  rw [sum_scaled,zero_smul]
  exact Conic.zero _

theorem full_grant (hi : I.admits p.sum) (hδ : 0 ≤ δ) (hk : δ ≤ 1)
    (hu : Budget I (scaled δ p) u) : Budget I p u := by
  have hn : 0 ≤ 1-δ := sub_nonneg.mpr hk
  have hf : I.admits (scaled (1-δ) p).sum := by
    rw [sum_scaled]
    exact hi.scale hn
  have h := add_grants hδ hn hu (unused_budget hf)
  rw [show δ+(1-δ) = 1 by abel,List.append_nil] at h
  simpa [scaled] using h

end VASS.Ordinary.Raw.Terminal.Redemption
