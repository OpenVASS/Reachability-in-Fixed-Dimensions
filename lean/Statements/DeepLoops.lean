import Statements.Periods
import Statements.Junction

/-! A loop between two large markings. Only coordinates changing
along some cycle need large stocks. The others are protected by
a potential floor on the underlying graph. -/

namespace VASS.Ordinary.Raw.Plane

variable {d : ℕ}

def Deep (G : List (Arc d)) (B : ℕ) (x : Config d) :=
  ∀ i, Live G i → B ≤ x.stock i

def Floors (G : List (Arc d)) (x : Config d) :=
  ∀ i, ¬Live G i → Floor G x i

def DeepLoop : Prop :=
  ∃ c, ∀ {d : ℕ} (G w : List (Arc d)) (x y : Config d) (L : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → cycleRank G ≤ 2 →
    Run G x w y → x.pc = y.pc → Floors G x →
    let B := elementary c L
    Deep G B x → Deep G B y → Flat G x y B

end VASS.Ordinary.Raw.Plane
