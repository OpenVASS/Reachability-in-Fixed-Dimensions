import Proofs.Upper.StockService.Basic

/-! A cut between movements can be placed at a shared comparison position.
The right sublist may begin at the same position as the last movement on the left. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

theorem offered_split (hs : OfferedList G C a b (u++v)) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ OfferedList G C a i u ∧ OfferedList G C i b v := by
  induction u generalizing a with
  | nil =>
    have hb : a ≤ b := by
      cases hs with
      | nil h => exact h
      | cons h h' => exact h.trans h'
    exact ⟨a,le_rfl,hb,.nil le_rfl,hs⟩
  | cons z u ih =>
    cases hs with
    | cons h _ hz hs =>
      obtain ⟨i,hi,hb,hu,hv⟩ := ih hs
      exact ⟨i,h.trans hi,hb,.cons h hi hz hu,hv⟩

theorem Service.shrinks {A R B : ℕ → ℕ} (ha : Monotone A) (hr : Monotone R)
    (hb : Monotone B) :
    Scales.Shrinks (fun i j => Service G C T x a b (A i) (R j) (B i) m) :=
  fun hi hj h => h.relax (ha hi) (hr hj) (hb hi)

end VASS.Ordinary.Raw.Terminal.Outer
