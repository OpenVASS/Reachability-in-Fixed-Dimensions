import Statements.RankSelection

/-! The unshifted base of OH §2. No control of the opening stock
or positivity condition is imposed, even in the presence of
unobserved physical movements. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.RankSelection

open Travel Chain Linear Linear.Ordered Linear.Grouping

def Affine (e c j : ℕ) :=
  ∀ {d L a b X h : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)),
    Scene G A H L →
    let V := silentSpace H A.waiting
    rankOn H A.waiting + rankOn V T ≤ 2*j+1 →
    b ≤ A.word.length → OfferedList G A a b m → Ledger.Paid T x m →
    selectionCost e 3 1 L ≤ X → Plan G A T x a b m c j X X h

def AffineBase : Prop := ∃ e f, ∀ c, f ≤ c → Affine e c 2

end VASS.Ordinary.Raw.Terminal.Outer.RankSelection
