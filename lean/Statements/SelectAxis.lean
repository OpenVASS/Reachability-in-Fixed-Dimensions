import Statements.LineChart

/-! The gain coordinate can be chosen at maximum absolute
displacement. Every coordinate with sufficiently small displacement
then vanishes on the selected direction. -/

namespace VASS.Ordinary.Raw

variable {d : ℕ}

def LargeAxis (J : Journey d) (p : Price d) (i : Fin d) (F B : ℕ) :=
  ∃ (A : Axis d) (k : Fin d) (C : Chart d),
    A.Valid J.graph p i B ∧ C.Valid J.graph p i k B ∧
    (effect J.word k).natAbs = distance J ∧ A.Support J.graph p i k ∧
    ∀ j, F*(effect J.word j).natAbs ≤ distance J →
      ¬A.Support J.graph p i j ∧ C.direction j = 0

def SelectAxis : Prop :=
  ∃ b c, ∀ {d : ℕ} (J : Journey d) (p : Price d) (i : Fin d) (L F : ℕ),
    d ≤ L → Served L J → cycleRank J.graph ≤ 3 →
    p.Proper J.graph → p.Small L → elementary b L ≤ F →
    0 < p.total J.start J.finish → F*p.total J.start J.finish ≤ distance J →
    Unfunded J F i → LargeAxis J p i F (elementary c L)

end VASS.Ordinary.Raw
