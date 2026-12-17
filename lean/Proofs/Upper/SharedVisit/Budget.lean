import Proofs.Upper.RetainStock.Account
import Proofs.Upper.AdvanceSupport.Scale

/-! Combine two grants before coarsening their residuals. The triangle
inequality on the residual is applied on every physical coordinate. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q f g u v r s t : List (Stock d)} {α β δ ε : ℝ}

theorem combine_budgets (hp : Budget I p u) (hq : Budget I q v) :
    Budget I (p++q) (u++v) := by
  have he : (p++q).sum - (u++v).sum = p.sum - u.sum + (q.sum - v.sum) := by
    rw [List.sum_append,List.sum_append]
    abel
  refine ⟨he.symm ▸ Conic.add hp.1 hq.1,?_⟩
  apply (Retain.shuffle hp.2 hq.2).trans
  have h := Preserves.single [p.sum-u.sum,q.sum-v.sum]
  rw [List.sum_cons,List.sum_singleton,← he] at h
  exact (Preserves.refl (u++v)).append h

theorem change_budget (h : Preserves p q) (hu : Budget I q u) :
    Budget I p u := by
  have he := hu.2
  rw [h.1] at he
  exact ⟨h.1 ▸ hu.1,h.trans he⟩

theorem unused_budget (h : I.admits p.sum) : Budget I p [] := by
  simpa [Budget] using And.intro h (Preserves.single p)

theorem split_allowance (hα : 0 ≤ α) (hβ : 0 ≤ β) (p : List (Stock d)) :
    Preserves (scaled (α+β) p) (scaled α p ++ scaled β p) := by
  constructor
  · rw [List.sum_append,sum_scaled,sum_scaled,sum_scaled,add_smul]
  rw [expense_append,expense_scaled hα,expense_scaled hβ,expense_scaled (add_nonneg hα hβ),
    add_smul]

end VASS.Ordinary.Raw.Terminal.Redemption
