import Statements.SplitRequest
import Proofs.Upper.PhysicalRequest.Theorem
import Proofs.Upper.SplitResidual.Theorem
import Proofs.Upper.SupplyStock.Gain

/-! Separate a small payment before pooling equal letters. Its total
variation is controlled on all coordinates even though the old residual
is controlled only after summing on the retained tests. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K E L k : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t f g : List (Stock d)}
    {C : Visit d P} {cs ds es us vs : List (Visit d P)} {α : ℝ}

theorem transfer_split (h : ResidualSplit Visit.letter Letter.generates T R cs p q r E)
    (ha : Preserves t (f++p)) :
    Preserves t ((f++q)++r) := by
  apply ha.trans
  rw [List.append_assoc]
  refine (Preserves.refl f).append ⟨?_,?_⟩
  · rw [List.sum_append,h.together.total]
  rw [expense_append,h.exactCost]

theorem small_bound (h : ResidualSplit Visit.letter Letter.generates T R cs p q r E)
    (hp : mass T (variation p.sum) ≤ (2+(requestCost d K n:ℝ))*α) :
    travel Finset.univ q ≤ smallFee d n K E * α := by
  apply h.cost.trans
  simp only [smallFee,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)

theorem prefix_fixed (hh : List.Forall₂ (fun v w => ∀ i ∈ R, v i = w i) p q) :
    ∀ k, ∀ i ∈ R, (p.take k).sum i = (q.take k).sum i := by
  induction hh with
  | nil => exact fun _ _ _ => rfl
  | cons h _ ih =>
    intro k i hi
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.take_succ_cons,List.take_succ_cons,List.sum_cons,List.sum_cons,
        Pi.add_apply,Pi.add_apply,h i hi,ih k i hi]

end VASS.Ordinary.Raw.Terminal.Retain
