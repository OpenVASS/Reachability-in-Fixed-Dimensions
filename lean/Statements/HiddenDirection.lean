import Statements.TestRedemption
import Statements.OuterLetters
import Statements.Ranks

/-! The change in an older stock following one rank loss lies on a single
physical line. In the exceptional case at width eight this also classifies
every proper deletion of tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping

/-- The coefficient of every possible exchange can be read at a fixed
omitted site. There is no positivity requirement on this direction. -/
def HiddenLine {d : ℕ} (H : Space d) (R D : Finset (Fin d)) :=
  ∃ i ∈ D \ R, ∃ v ∈ silentSpace H R, v i = 1 ∧
    ∀ x ∈ H, ∀ y ∈ H, (∀ k ∈ R, x k = y k) →
      ∀ j ∈ D, x j - y j = (x i - y i) * v j

def HiddenDirection : Prop :=
  ∀ {d : ℕ} (H : Space d) (R D : Finset (Fin d)), R ⊆ D →
    rankOn H R + 1 = rankOn H D → HiddenLine H R D

def LateTests : Prop :=
  ∀ {d P B r k L s h U : ℕ} (G : List (Arc d)) (H : Space d)
    (J : Finset (Fin d)) (C : Chunk d),
    Outer.Late G H J C P B r k L s h U → d ≤ r+5 →
    let D := J \ C.waiting
    let K := silentSpace H C.waiting
    ∀ R, R ⊂ D →
      (Compressible K R ∧ Rank.charge (rankOn K R) false ≤ 1) ∨
      (rankOn K R = 2 ∧ HiddenLine K R D ∧ Rank.charge (rankOn K R) true = 2 ∧
        Rank.charge (rankOn K R) false = 3) ∨
      (D.card = 4 ∧ R.card = 3 ∧ rankOn K R = 3 ∧ Determines K R D ∧
        ∀ T, T ⊂ R → rankOn K T < 3)

end VASS.Ordinary.Raw.Terminal.Redemption
