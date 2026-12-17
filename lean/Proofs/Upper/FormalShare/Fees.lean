import Statements.FormalShare
import Proofs.Upper.VisitBudget.Theorem
import Proofs.Upper.ShareBits.Theorem

/-! The same integral rows that control a retained visit define
its lifted cone. The deposit can therefore use the original
comparison bits after shortening. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

theorem fees_apply (I : Letter d P) (v : Allowance d) (i : Fee d P) :
    fees I i v = Sum.elim (fun a => evaluate (row I a) v.1)
      (Sum.elim (fun j => v.2 j + v.1 j) (fun j => v.2 j - v.1 j)) i := by
  rcases i with i | i | i <;> simp [fees,evaluate,LinearMap.sum_apply]

theorem fees_allowance (I : Letter d P) (m : List (Stock d)) (i : Fee d P) :
    fees I i (allowance m) = spent I m i := fees_apply _ _ _

theorem fees_iff (I : Letter d P) (v : Allowance d) :
    (∀ i, 0 ≤ fees I i v) ↔ I.admits v.1 ∧ ∀ j, |v.1 j| ≤ v.2 j := by
  simp only [fees_apply]
  constructor
  · intro h
    refine ⟨row_test (fun i => h (.inl i)),fun j => abs_le.mpr ⟨?_,?_⟩⟩
    · exact neg_le_iff_add_nonneg'.mpr (h (.inr (.inl j)))
    exact sub_nonneg.mp (h (.inr (.inr j)))
  rintro ⟨hv,h⟩ (a|i|i)
  · exact row_nonneg hv _
  · exact neg_le_iff_add_nonneg'.mp (abs_le.mp (h i)).1
  exact sub_nonneg.mpr (abs_le.mp (h i)).2

theorem sound_fees (I : Letter d P) : SoundRows I (fees I) := by
  constructor
  · intro x hx
    exact (fees_iff _ _).mpr ⟨hx,fun _ => le_rfl⟩
  intro t ht
  apply (fees_iff _ _).mpr
  exact ⟨Conic.zero _,fun j => by simpa using ht j⟩

theorem fees_below : BelowRows (fees I) (allowance p) (allowance q) ↔ Budget I q p := by
  rw [budget_iff]
  simp only [BelowRows,fees_allowance]
  rfl

end VASS.Ordinary.Raw.Terminal.Redemption
