import Statements.Playback
import Statements.Upper

/-! Bit costs of the lifted support, integral generators and
approximate returns in the joint rank-three base. The coefficient
of the large gap parameter is elementary in the dimension alone. -/

namespace VASS.Ordinary.Travel

def ReturnBits : Prop :=
  ∃ c, ∀ (d L V M B : ℕ), 2 ≤ B → L ≤ B → V ≤ B → M ≤ 2^(B+1) →
    let Z := 2^((B+1)*elementary c d)
    liftSize d L V M ≤ Z ∧ endSize d L V M ≤ Z ∧ pieceSize d L V M ≤ Z ∧
    coverSize d L V M ≤ Z ∧
    ∀ E, 1 ≤ E →
      let H := 16*(E*E)*Z^5
      multiplier d L V M E ≤ H ∧ pieceSize d L V M + returnSize d L V M E ≤ H

end VASS.Ordinary.Travel
