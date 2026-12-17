import Statements.SelectAxis

/-! Exactly two unfunded sites. Their weighted sum is a multiple
of the price on the cycle space. The multiple may vanish. -/

namespace VASS.Ordinary.Raw

variable {d : ℕ}

def Opposite (G : List (Arc d)) (p : Price d) (i j : Fin d) (B : ℕ) :=
  ∃ (a b : ℕ) (t : ℤ), 0 < a ∧ 0 < b ∧ a ≤ B ∧ b ≤ B ∧ t.natAbs ≤ B ∧
    ∀ c, SimpleCycle G c →
      (a : ℤ)*effect c i+(b : ℤ)*effect c j = t*cost p.row c

def ExactlyTwo (J : Journey d) (F : ℕ) (i j : Fin d) :=
  i ≠ j ∧ Unfunded J F i ∧ Unfunded J F j ∧
    ∀ k, Unfunded J F k → k = i ∨ k = j

def TwoRule : Prop :=
  ∀ {d : ℕ} (J : Journey d) (p : Price d) (i j : Fin d) (F B : ℕ),
    Run J.graph J.start J.word J.finish → p.Proper J.graph →
    LargeAxis J p i F B → Unrelated J F →
    i ≠ j → Unfunded J F i → Unfunded J F j →
    ExactlyTwo J F i j ∧ Opposite J.graph p i j B

open Chain

def AlongTest (a c e t : ℕ) :=
  ∃ b, ∀ {d : ℕ} (J : Journey d) (L : ℕ) (p : Price d) (i j : Fin d),
    0 < L → d ≤ L → Served L J → cycleRank J.graph = 3 → Separated J.graph →
    Residual J (elementary t L) → p.Proper J.graph → p.Small (elementary a L) →
    let F := elementary e L
    let B := elementary c L
    F * p.total J.start J.finish ≤ distance J → ExactlyTwo J F i j →
    LargeAxis J p i F B → Opposite J.graph p i j B → HasPorts J (elementary b L)

def AlongImplication : Prop :=
  ∃ a c e₀, ∀ e t, e₀ ≤ e → (AlongTest a c e t ↔ GapPorts 3)

end VASS.Ordinary.Raw
