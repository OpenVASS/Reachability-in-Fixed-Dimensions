import Statements.BoostPorts

/-! Guard comparisons on the ambient cycle space. The degree
estimate allows a factor three per physical coordinate. The
exceptional visit may assume all unfunded pairs are incomparable. -/

namespace VASS.Ordinary.Raw

open Chain

variable {d : ℕ}

def Incomparable (J : Journey d) (L : ℕ) :=
  ∀ i j, i ≠ j → BothSigns J.graph i → BothSigns J.graph j →
    Dominates J.graph i j → Reserved J L i ∨ Reserved J L j

def GuardCuts : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (L D : ℕ),
    d ≤ L → cycleRank G ≤ 3 → Separated G →
    (∀ K : Journey d, K.graph = G → Served L K → Incomparable K L → HasPorts K D) →
    ∀ J : Journey d, J.graph = G → Served L J →
      HasPorts J ((D+elementary c L)*3^d)

def Unrelated (J : Journey d) (F : ℕ) :=
  ∀ i j, i ≠ j → Unfunded J F i → Unfunded J F j → ¬Dominates J.graph i j

def CutTest (a e t f : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Served L J → cycleRank J.graph = 3 →
    Separated J.graph →
    Exceptional J (elementary a L) (elementary e L) (elementary t L) (elementary f L) →
    Unrelated J (elementary f L) → Unrelated J 1 → HasPorts J (elementary c L)

def CutImplication : Prop :=
  ∃ a, ∀ e t f, CutTest a e t f ↔ GapPorts 3

end VASS.Ordinary.Raw
