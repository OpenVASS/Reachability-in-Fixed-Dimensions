import Statements.StockLedger

/-! Two complete sections can realize a list whose individual
movements have uniform weak signs on the tested coordinates.
The resulting assignment needs only the two endpoint tests. -/

namespace VASS.Linear.Ledger

open Ordered Selection

def OneSided {d : ℕ} (T : Finset (Fin d)) (p : List (Stock d)) : Prop :=
  ∀ v ∈ p, (∀ i ∈ T, 0 ≤ v i) ∨ (∀ i ∈ T, v i ≤ 0)

def SignedPool : Prop :=
  ∀ {d : ℕ} {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
    (T : Finset (Fin d)) (cs ds es : List X) (p : List (Stock d)),
    Greedy.Uses f S cs → Greedy.Full f S ds → Greedy.Full f S es →
    Assigned f C cs p → OneSided T p →
    ∃ u, Assigned f C (ds++es) u ∧ Preserves p u ∧
      ∀ x : Stock d, (∀ i ∈ T, 0 ≤ x i) → (∀ i ∈ T, 0 ≤ (x+p.sum) i) → Paid T x u

end VASS.Linear.Ledger
