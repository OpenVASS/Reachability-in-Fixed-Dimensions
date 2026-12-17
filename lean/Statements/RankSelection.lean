import Statements.NestedSelection

/-! Selection with a lower call for the entire range of projected and
stock ranks in HD (3). The space of the stock movements is retained
even when the control graph is changed. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d : ℕ}

structure Scene (G : List (Arc d)) (A : Chunk d) (H : Space d) (L : ℕ) : Prop where
  dim : d ≤ L
  length : G.length ≤ L
  updates : BoundUpdates G L
  space : cycleSpace G ≤ H
  run : Run G A.start A.word A.finish
  entry : ∀ i ∈ A.waiting, A.start.stock i ≤ L
  active : Responsive A.waiting H

/-- A description of the original silent space survives every store. -/
def SmallKernel (V : Space d) (L : ℕ) :=
  ∃ (H : Space d) (W : Finset (Fin d)), SmallSpace H L ∧ V = silentSpace H W

/-- Along a branch, the test count can be multiplied by the next
local size once per level. This also bounds the number of final sites. -/
def Plan (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) (x : Stock d)
    (a b : ℕ) (m : List (Stock d)) (c j k L h : ℕ) :=
  NestedWindows d c j k L h (fun M t => Service G A T x a b M t (k*M^j) m)

def Ranked (e c j : ℕ) :=
  ∀ {d L a b X h : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)),
    Scene G A H L →
    let V := silentSpace H A.waiting
    SmallKernel V L → (∃ z ∈ V, Available T z) →
    rankOn H A.waiting + rankOn V T ≤ 2*j+2 →
    b ≤ A.word.length → OfferedList G A a b m → x ∈ V → Ledger.Paid T x m →
    selectionCost e 3 1 L ≤ X → Plan G A T x a b m c j X X h

def PositiveSelection : Prop := ∃ e c, ∀ j, 2 ≤ j → Ranked e c j

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
