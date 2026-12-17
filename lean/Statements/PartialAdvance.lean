import Statements.AdvanceStock

/-! An advance can use a fraction of the old entrance on the omitted
tests. Only the mass on retained tests enters the gain estimate. -/

namespace VASS.Linear.Ledger

open Ordered Selection

def lending {d : ℕ} (T R : Finset (Fin d)) (x : Stock d) : Stock d :=
  fun i => if i ∈ T \ R then x i else 0

def PartialAdvance : Prop :=
  ∃ c, ∀ d n M : ℕ,
    let E := Ordinary.elementary c (d+n+M)
    2 ≤ E ∧ ∀ {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
      (T R : Finset (Fin d)) (cs ds : List X) (x : Stock d) (p : List (Stock d)) (α : ℝ),
      R ⊆ T → SmallColumns C M → cs.length ≤ n → Greedy.Uses f S cs →
      Greedy.Complete f S T.card ds → Assigned f C cs p → Paid T x p →
      0 ≤ α → α ≤ 1 →
      ∃ r t, Advance f C T (α • lending T R x) x cs ds p r t ∧
        (∀ i ∈ T, (1-α)*x i ≤ x i + r.sum i) ∧
        (∀ i ∈ R, 0 ≤ r.sum i) ∧
        ∀ u, u <+: p → ∀ i ∈ R,
          α * (x i + u.sum i) ≤ E * (E * r.sum i + α * mass R x)

end VASS.Linear.Ledger
