import Statements.PortTest
import Statements.Scheme

/-! A corrected price on edges. In rank at most three the portions
of zero cost are planar. A large-cost alternative may demand a
linear multiple of the bit bound R for the new port values. -/

namespace VASS.Ordinary.Raw

variable {d : ℕ}

structure Price (d : ℕ) where
  row : Row d
  potential : ℕ → ℤ

namespace Price

variable (p : Price d)

def fee (a : Arc d) :=
  pairing p.row a.change + p.potential a.src - p.potential a.dst

def level (x : Config d) := Linear.read p.row x.stock - p.potential x.pc

def total (x y : Config d) := (p.level y - p.level x).toNat

def Proper (G : List (Arc d)) :=
  (∀ a ∈ G, 0 ≤ p.fee a) ∧ ∃ w, SimpleCycle G w ∧ 0 < cost p.row w

def Potentials : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (f : Row d) (M : ℕ),
    CycleNonnegative G f → (∀ a ∈ G, (pairing f a.change).natAbs ≤ M) →
    ∃ p : Price d, p.row = f ∧ (∀ a ∈ G, 0 ≤ p.fee a) ∧
      ∀ i, -((G.length*M : ℕ) : ℤ) ≤ p.potential i ∧ p.potential i ≤ 0

def Literal : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (x y : Config d) (w : List (Arc d))
    (p : Price d) (L : ℕ), d ≤ L → G.length ≤ L → BoundUpdates G L →
    cycleRank G ≤ 3 → p.Proper G → Run G x w y →
    Flat G x y ((p.total x y+1)*elementary c L)

open Chain

def LargeCase (J : Journey d) (D K : ℕ) :=
  ∀ R, D ≤ R → K*R ≤ p.total J.start J.finish →
    ∃ A : Model d, A.Realizes J D R

def LogTest : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (p : Price d) (L D K : ℕ),
    d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L → cycleRank J.graph ≤ 3 →
    p.Proper J.graph → Run J.graph J.start J.word J.finish →
    0 < K → p.LargeCase J D K → HasPorts J (elementary c (L+D+K))

end Price
end VASS.Ordinary.Raw
