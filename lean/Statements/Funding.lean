import Statements.LogInventory

/-! The ordinary logarithmic scheduling case and the restriction
to two distinct unfunded coordinates. -/

namespace VASS.Ordinary.Raw

open Chain

variable {d : ℕ}

def Unfunded (J : Journey d) (H : ℕ) (i : Fin d) :=
  BothSigns J.graph i ∧ H*max (J.start.stock i) (J.finish.stock i) < distance J

def LogRule : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L H : ℕ) (i : Fin d),
    0 < L → d ≤ L → Served L J → (∀ j, Unfunded J H j → j = i) →
    let B := elementary c (L+H)
    ShallowAt J B ∨ ∀ R, B ≤ R → B*R ≤ distance J →
      (∀ p : Price d, p.Proper J.graph → B*R ≤ p.total J.start J.finish) →
      ∃ A : Model d, A.Realizes J B R

def OrdinaryCase : Prop :=
  ∀ e, ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ) (i : Fin d),
    0 < L → d ≤ L → Served L J → cycleRank J.graph ≤ 3 →
    (∀ j, Unfunded J (elementary e L) j → j = i) → HasPorts J (elementary c L)

def TwinTest (a e t f : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Ready L (.visit J) → cycleRank J.graph = 3 →
    Residual J (elementary t L) → NearBoundary J (elementary a L) (elementary e L) →
    (∃ i j, i ≠ j ∧ Unfunded J (elementary f L) i ∧ Unfunded J (elementary f L) j) →
    HasPorts J (elementary c L)

def TwinImplication : Prop :=
  ∃ a, ∀ e t f, TwinTest a e t f ↔ GapPorts 3

end VASS.Ordinary.Raw
