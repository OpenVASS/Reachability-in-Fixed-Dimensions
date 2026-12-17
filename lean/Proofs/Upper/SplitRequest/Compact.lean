import Proofs.Upper.SplitRequest.Supply
import Proofs.Upper.SplitRequest.Alignment

/-! Coarsen each visit in the two receiving sections while leaving
the initial visits unchanged. This preserves payment at all tests
and does not increase the total variation. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K E L k : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t f g : List (Stock d)}
    {C : Visit d P} {cs ds es us vs : List (Visit d P)} {α : ℝ}

theorem pool_sections {j k : ℕ} (hv : Visits G A a j vs) (he : Visits G A j k es)
    (hp : Ledger.Paid T x (moves (cs++vs++es))) :
    Ledger.Paid T x (moves cs++pooled vs++pooled es) ∧
    Preserves (moves (cs++vs++es)) (moves cs++pooled vs++pooled es) := by
  rw [moves_append,moves_append] at hp ⊢
  refine ⟨?_,((Preserves.refl _).append hv.coarsens.1.preserves).append
    he.coarsens.1.preserves⟩
  apply (hp.first.first.append (paid_coarsen hv.coarsens.1 hp.first.last)).append
  rw [List.sum_append,pooled_total,← List.sum_append]
  exact paid_coarsen he.coarsens.1 hp.last

theorem pool_split (h : SplitPlan G A T R n K E a b x α cs ds p (f++g) r)
    (hc : Preserves (moves ds) t) :
    Preserves (moves cs) (t++f++g++r) ∧ travel Finset.univ (t++f++g) ≤
      ((requestCost d K n+smallFee d n K E:ℕ):ℝ)*α := by
  have hm : Preserves (moves ds++(f++g)) (t++f++g) := by
    rw [List.append_assoc t]
    exact hc.append (.refl _)
  exact ⟨h.account.trans (hm.append (.refl _)),
    (mass_le (fun i _ => hm.2 i)).trans h.allowance⟩

theorem Sections.finish (h : Sections G A T R n K E a b x α cs vs es ds f g p q r) :
    ∀ i ∈ T, (moves (cs++vs++es)).sum i = (moves ds++f++g++p++q).sum i := by
  intro i hi
  rw [← h.account.1,List.sum_append,Pi.add_apply,h.zero i hi,add_zero]

end VASS.Ordinary.Raw.Terminal.Retain
