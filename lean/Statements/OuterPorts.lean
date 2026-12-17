import Statements.ThinStore
import Statements.Potential

/-! Projection of a replacement recovers the old displacement
condition. The original floor and level constraints can be read
at the individual controls, also for new boundary stocks. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

namespace Outer

variable {d : ℕ}

def shift (c : ℕ → Row d) (p q : ℕ) (v : Stock d) : Stock d :=
  v + liftRow (c q) - liftRow (c p)

def signedChange (c : ℕ → Row d) (p q : ℕ) (a b : Stocking d) : Stock d :=
  liftMark b - liftMark a - (liftRow (c q) - liftRow (c p))

structure PortChange (H : Space d) (J : Finset (Fin d)) (c : ℕ → Row d)
    (p q : ℕ) (a b : Stocking d) (M : ℕ) : Prop where
  relative : signedChange c p q a b ∈ H
  fixed : ∀ i ∉ J, (b i : ℤ) - a i = c q i - c p i
  floor : Spine.Floor J c p a ↔ Spine.Floor J c q b
  transmit : ∀ v, liftMark a - v ∈ H ↔ liftMark b - shift c p q v ∈ H
  forward : ∀ E, Level H E a → Level H (E+M+M) b
  backward : ∀ E, Level H E b → Level H (E+M+M) a

end Outer

def OuterPorts : Prop :=
  ∀ {d L : ℕ} (F : Journey d), Used F L →
    let M := F.graph.length * L
    ∃ c, Offsets F.graph F.start c M ∧
      ∀ H : Space d, cycleSpace F.graph ≤ H →
      ∃! J, Supported J H ∧ Responsive J H ∧ Spine.Floor J c F.start.pc F.start.stock ∧
        ∀ (s : Chain d) x y, s.Represents F.graph x y →
          ∀ a b k, s.Exec a b k → Outer.PortChange H J c x.pc y.pc a b M

end VASS.Ordinary.Raw.Terminal
