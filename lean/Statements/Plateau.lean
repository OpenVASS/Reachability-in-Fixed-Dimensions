import Statements.PartialAdvance

/-! A complete supply on each side makes every tested stock positive
throughout the central word whenever it was positive at any old cut.
One further full section follows the central word. Its cuts are covered
by the same lower bound. -/

namespace VASS.Linear.Ledger

open Ordered Selection

def Plateau : Prop :=
  ∃ c, ∀ d n M : ℕ,
    let E := Ordinary.elementary c (d+n+M)
    2 ≤ E ∧ ∀ {X I : Type} (f : X → I) (S : Finset I) (C : I → Stock d → Prop)
      (T : Finset (Fin d)) (cs ds ms es : List X) (x : Stock d) (p : List (Stock d)),
      SmallColumns C M → cs.length ≤ n → Greedy.Uses f S cs →
      Greedy.Complete f S T.card ds → Greedy.Full f S ms →
      Greedy.Complete f S T.card es → Assigned f C cs p → Paid T x p →
      ∃ r t u s, Assigned f C ds r ∧ Assigned f C cs t ∧
        Assigned f C ms u ∧ Assigned f C es s ∧ Paid T x (r++t++u++s) ∧
        Preserves p (r++t++u++s) ∧
        ∀ i ∈ T, ∀ v, v <+: p → ∀ w, w <+: t++u →
          x i + v.sum i ≤ E * ((x+r.sum) i + w.sum i)

end VASS.Linear.Ledger
