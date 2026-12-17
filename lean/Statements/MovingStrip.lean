import Statements.Peeling

/-! A strip with two opposing work readings. The fixed offsets
of the strip walls may vary at every cut by up to T. A closed
formula using eight multiplicities preserves the work guards at
all cuts. The number n of positions is a unary parameter in the
coefficient bounds, independent of the original multiplicities. -/

namespace VASS.Ordinary.Raw.Reward.Layers

open Finset

structure Frame where
  x : ℕ
  y : ℕ
  fixed : ℕ → ℕ
  column : Key → Packet

namespace Frame

def packet (F : Frame) (v : Key → ℕ) := ∑ k, v k • F.column k
def start (F : Frame) (p : ℕ) (v : Key → ℕ) := F.x+p*(F.packet v).1
def other (F : Frame) (q : ℕ) (v : Key → ℕ) := F.y+q*(F.packet v).2.1
def counts (F : Frame) (v : Key → ℕ) := F.fixed+(F.packet v).2.2

def Small (F : Frame) (n B : ℕ) :=
  F.x+F.y ≤ B ∧ ∀ k < n, F.fixed k ≤ B

def Backs (F : Frame) (n T p q X Y : ℕ) (d : ℕ → ℤ) (m : ℕ → ℕ) :=
  ∀ v, Protects n T p q X Y d m (F.start p v) (F.other q v) (F.counts v)

def Holds (F : Frame) (n p q X Y : ℕ) (d g : ℕ → ℤ) (m : ℕ → ℕ) (z : Key → ℕ) :=
  F.start p z = X ∧ F.other q z = Y ∧ score d (F.counts z) n = score d m n ∧
  score g (F.counts z) n = score g m n ∧ ∑ k, z k ≤ X+Y

end Frame

def fee (n L T p q : ℕ) := surplus (span n L)+n*(residual T p q*L)

def frameSize (n L T p q : ℕ) :=
  residual T p q + (p+q+1)*exceptions (span n L)

def MovingStrip : Prop :=
  ∀ (n L T p q X Y : ℕ) (d g : ℕ → ℤ) (m : ℕ → ℕ),
    0 < p → 0 < q → Steps n d → (∀ k < n, (g k).natAbs ≤ L) →
    (∀ k < n, d k = 0 → g k ≤ 0) → Allows n T p q X Y d m →
    ((fee n L T p q + (X+Y)*L : ℕ) : ℤ) < score g m n →
    ∃ (F : Frame) (z : Key → ℕ), F.Small n (frameSize n L T p q) ∧
      (∀ t, Admissible n d g L (F.column t)) ∧
      F.Backs n T p q X Y d m ∧ F.Holds n p q X Y d g m z

end VASS.Ordinary.Raw.Reward.Layers
