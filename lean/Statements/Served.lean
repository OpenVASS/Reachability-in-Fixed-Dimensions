import Statements.GroupedPorts
import Statements.PortJoin

/-! Splitting visits within their ambient component. Entry and exit
floors suffice for all the ordinary scheduling cases. -/

namespace VASS.Ordinary.Raw

open Chain

variable {d : ℕ}

def boost (x : Config d) (i : Fin d) (n : ℕ) : Config d :=
  ⟨x.pc,fun j => x.stock j + if j = i then n else 0⟩

def inflate (J : Journey d) (i : Fin d) (n : ℕ) : Journey d :=
  { J with start := boost J.start i n, finish := boost J.finish i n }

def ServedCut : Prop :=
  ∀ {d : ℕ} (J : Journey d) (L : ℕ), Served L J →
    ∀ (x y : Config d) (u v w : List (Arc d)), Run J.graph J.start u x →
    Run J.graph x v y → Run J.graph y w J.finish →
    Served L ⟨J.graph,v,x,y⟩

def ServedBoost : Prop :=
  ∀ {d : ℕ} (J : Journey d) (L : ℕ), Served L J →
    ∀ (i : Fin d) (n : ℕ), Served L (inflate J i n)

/-- Enough at both ends to cover the loss on the entire old word.
This property passes to any intervening piece. -/
def Reserved (J : Journey d) (L : ℕ) (i : Fin d) :=
  J.word.length * L ≤ min (J.start.stock i) (J.finish.stock i)

def ReserveCut : Prop :=
  ∀ {d : ℕ} (J : Journey d) (L : ℕ), BoundUpdates J.graph L →
    ∀ (x y : Config d) (u v w : List (Arc d)), J.word = u ++ v ++ w →
    Run J.graph J.start u x → Run J.graph y w J.finish →
    ∀ i, Reserved J L i → Reserved ⟨J.graph,v,x,y⟩ L i

def ServedTest :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Served L J → cycleRank J.graph = 3 →
    Separated J.graph → HasPorts J (elementary c L)

def ServedRule : Prop := ServedTest ↔ GapPorts 3

def Exceptional (J : Journey d) (M H T F : ℕ) :=
  Residual J T ∧ NearBoundary J M H ∧
    ∃ i j, i ≠ j ∧ Unfunded J F i ∧ Unfunded J F j

def ServedCases : Prop :=
  ∃ a, ∀ e t f, ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Served L J → cycleRank J.graph = 3 →
    HasPorts J (elementary c L) ∨
      Exceptional J (elementary a L) (elementary e L) (elementary t L) (elementary f L)

end VASS.Ordinary.Raw
