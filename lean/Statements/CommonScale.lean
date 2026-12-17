import Statements.ReturnBits
import Statements.GapPorts

/-! A common terminal scale. B and R are the endpoints of the
empty gap. P bounds all the smaller bit costs, W is the common
bound on the native travel exponents. The scale T is chosen as a
multiple of the return multiplier, after the gap is fixed. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel

def spacing (W : ℕ) := 1024*(W+1)
def unit (R W : ℕ) := 2^(R / spacing W)
def quota (R W : ℕ) := 2^(R+R/4 - 40*(R / spacing W))
def accuracy (S : ℕ) := S^64
def allowance (S : ℕ) := S^150

structure Scale (P R W S Q T : ℕ) : Prop where
  positive : 2 ≤ S
  data : 2^P ≤ S
  exponent : W ≤ S
  low : S^(150*(W+1)) ≤ 2^R
  affine : 2^R*S^128 ≤ Q
  lower : Q*S^40 = 2^(R+R/4)
  scale : Q*S^40 ≤ T
  ceiling : T ≤ 2*(Q*S^40)
  ports : T*S+Q ≤ portLimit R
  bits : T*S+Q ≤ 2^(allowance S)

def ScaleRule : Prop :=
  ∀ P R W K : ℕ, 0 < P → W ≤ P → spacing W * P ≤ R →
    0 < K → K ≤ unit R W ^ 137 →
    ∃ t, Scale P R W (unit R W) (quota R W) (t*K)

def PoolScale : Prop :=
  ∃ c, ∀ d L V B P R W : ℕ, 2 ≤ B → L ≤ B → V ≤ B → B ≤ P →
    (B+1)*elementary c d ≤ P → W ≤ P → spacing W*P ≤ R →
    let S := unit R W
    let Q := quota R W
    let M := 2^(B+1)
    let E := accuracy S
    let K := multiplier d L V M E
    let U := pieceSize d L V M + returnSize d L V M E
    ∃ t, Scale P R W S Q (t*K) ∧ K ≤ S^137 ∧ U ≤ S^137 ∧
      pieceSize d L V M * V ≤ S*S ∧ V*U < 2^R ∧
      ∀ D A, D ≤ S → A ≤ S → deviation t K D A V E + A*U*V ≤ Q ∧
        t*D*(A*U) ≤ (t*K)*S^139

end VASS.Ordinary.Raw.Terminal
