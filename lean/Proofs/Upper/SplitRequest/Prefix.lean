import Proofs.Upper.SplitRequest.Transfer

/-! Reinstating the small residuals is exact at every old visit
boundary on the rows with fixed requests. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K E L k : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t f g : List (Stock d)}
    {C : Visit d P} {cs ds es us vs : List (Visit d P)} {α : ℝ}

theorem prefix_supply (hr : R ⊆ T) (hp : Ledger.Paid T x (moves cs))
    (hm : ∀ k, ∀ i ∈ R,
      (moves (cs.take k)).sum i = (moves (ds.take k)).sum i + (q.take k).sum i) :
    ∀ k, ∀ i ∈ R, 0 ≤ x i + (moves (ds.take k)).sum i + (q.take k).sum i := by
  intro k i hi
  rw [add_assoc,← hm k i hi]
  apply hp _ _ i (hr hi)
  exact ⟨moves (cs.drop k),by rw [← moves_append,List.take_append_drop]⟩

theorem pooled_total (cs : List (Visit d P)) : (pooled cs).sum = (moves cs).sum := by
  induction cs with
  | nil => rfl
  | cons C cs ih => rw [moves_cons,List.sum_append,← ih]; rfl

theorem pooled_cut (cs : List (Visit d P)) (k : ℕ) :
    ((pooled cs).take k).sum = (moves (cs.take k)).sum := by
  rw [pooled,← List.map_take]
  exact pooled_total _

theorem prefix_payment (h : ∀ k, ∀ i ∈ R,
    0 ≤ x i + (moves ((us++vs++es).take k)).sum i + ((p++q).take k).sum i)
    (hl : p.length = (us++vs).length) :
    ∀ k, ∀ i ∈ R, 0 ≤ (x+(moves us++pooled vs).sum) i +
      ((pooled es).take k).sum i + p.sum i + (q.take k).sum i := by
  intro k i hi
  have hm := h ((us++vs).length+k) i hi
  rw [List.take_length_add_append,← hl,List.take_length_add_append,
    moves_append,moves_append,List.sum_append,List.sum_append,List.sum_append,
    Pi.add_apply,Pi.add_apply,Pi.add_apply] at hm
  rw [pooled_cut,List.sum_append,pooled_total,Pi.add_apply,Pi.add_apply]
  linarith only [hm]

end VASS.Ordinary.Raw.Terminal.Retain
