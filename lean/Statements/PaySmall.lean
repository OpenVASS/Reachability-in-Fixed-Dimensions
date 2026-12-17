import Statements.SplitResidual

/-! Use the payment section for all earlier small movements. Its own
small movements keep their positions. On D the resulting debits never
precede the corresponding surplus. The other tests use a fixed reserve. -/

namespace VASS.Linear.Ledger

open Ordered Selection

def PaySmall : Prop :=
  ∀ {d : ℕ} {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
    (T D : Finset (Fin d)) (cs ds : List X) (x : Stock d)
    (p q a : List (Stock d)),
    Greedy.Uses f S cs → Greedy.Full f S ds →
    Assigned f C cs p → Assigned f C ds q → Assigned f C ds a →
    (∀ v ∈ p, ∀ i ∈ D, v i ≤ 0) →
    (∀ k : ℕ, ∀ i ∈ D,
      0 ≤ x i + (a.take k).sum i + p.sum i + (q.take k).sum i) →
    Paid (T \ D) (x-expense p-expense q) a →
    ∃ s u, Assigned f C ds s ∧ Assigned f C ds u ∧ Preserves (p++q) s ∧
      Together a s u ∧ Paid T x u ∧ Preserves (a++p++q) u ∧
      ∀ k : ℕ, ∀ i ∈ D, p.sum i + (q.take k).sum i ≤ (s.take k).sum i

end VASS.Linear.Ledger
