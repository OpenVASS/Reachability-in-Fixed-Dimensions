import Statements.ShortCase

/-! Large factors in the interval test. When both the price and
one work reading are large there are sufficient simultaneous
gains at both ports, even if the other reading never becomes large. -/

namespace VASS.Ordinary.Raw.Reward

variable {d : ℕ}

def room (J : Journey d) (i j : Fin d) :=
  max (max (J.start.stock i) (J.finish.stock i))
      (max (J.start.stock j) (J.finish.stock j))

def RoomRule : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (π : Price d) (i j k : Fin d) (σ : ℤ) (L F T : ℕ),
    0 < L → d ≤ L → Served L J → Sector J π i j k σ F L →
    let B := elementary c L
    (T+1)*B ≤ π.total J.start J.finish → (T+1)*B ≤ room J i j →
    ShallowAt J B ∨ ∃ P : Sheet d, P.Describes J B T

end VASS.Ordinary.Raw.Reward
