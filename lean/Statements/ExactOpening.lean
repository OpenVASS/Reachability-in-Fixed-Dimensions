import Statements.OrdinarySplit

/-! An opening in the tested projection admits a reservation with
empty deposit, zero credit and every physical coordinate protected.
This also handles a single rank loss with a representable opening. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.RankSelection

def ExactFragment : Prop :=
  ∀ {d L a b e c j X h : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)),
    Reservation.Inherited e c j → Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → rankOn H A.waiting + rankOn V T ≤ 2*j+1 →
    b ≤ A.word.length → OfferedList G A a b m → Ledger.Paid T x m → Represents V T x →
    selectionCost e 3 1 L ≤ X → Plan G A T x a b m c j X X h

def ExactOpening : Prop :=
  ∀ e w, ∃ f, ∀ {d L a b c r X h : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (α : ℝ),
    3 ≤ r → Reservation.Inherited e c (r-1) → Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → 0 < rankOn V T → rankOn H A.waiting + rankOn V T ≤ 2*r →
    b ≤ A.word.length → OfferedList G A a b m → Ledger.Paid T x m → Represents V T x →
    0 ≤ α → Ledger.Floor T x m α → travel T m ≤ (selectionCost w 3 1 L : ℝ)*α →
    selectionCost f 3 1 L ≤ X → Plan G A T x a b m c (r-1) X X h

end VASS.Ordinary.Raw.Terminal.Redemption
