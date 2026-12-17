import Statements.FreeTape

/-! From a long sequence of normalized powers to eight adjustable
counts. The balance equations use all physical coordinates. Guard
conditions are two affine lower bounds per coordinate, even when
the other counters and both ports are allowed to vary. -/

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Finset Journey

variable {d : ℕ}

def strip (n L : ℕ) := n*L+L
def fixedSize (n L p q : ℕ) := frameSize n L (strip n L) p q
def extent (n L p q : ℕ) := n*L + n*(fixedSize n L p q*L)
def keep (n L p q : ℕ) := L + extent n L p q + extent n L p q
def rate (L : ℕ) := L*L+L*L
def large (n L p q : ℕ) := fee n L (strip n L) p q + n*L

def Admits (A : Tape d) (G : List (Arc d)) (π : Price d) (i j : Fin d)
    (p q L : ℕ) (x : Config d) (F : Frame) (X Y : Stocking d) (v : Key → ℕ) :=
  (∀ l, A.read X (F.counts v) A.length l = Y l) ∧
    F.start p v ≤ X i ∧ F.other q v ≤ X j ∧
    ∀ l, l ≠ i → l ≠ j →
      (ActiveAt G π l → keep A.length L p q + rate L * ∑ t, v t ≤ min (X l) (Y l)) ∧
      (¬ActiveAt G π l → min (strip A.length L) (x.stock l) ≤ X l)

def TapeFit : Prop :=
  ∀ {d : ℕ} (A : Tape d) (G : List (Arc d)) (π : Price d) (i j k : Fin d) (σ : ℤ)
    (p q L : ℕ) (x y : Config d) (w : List (Arc d)) (C : Chart d),
    0 < p → p ≤ L → 0 < q → q ≤ L → σ.natAbs = 1 →
    A.Valid G π i j p q L x y → Run G x w y → C.Valid G π i k L →
    ¬Repeatable (unpaid π G) i k σ →
    let S := x.stock i+x.stock j
    ((large A.length L p q + S*L : ℕ) : ℤ) < gain k σ w →
    Reserves ⟨G,w,x,y⟩ π i j (keep A.length L p q + rate L*S) →
    ∃ (F : Frame) (z : Key → ℕ),
      F.Small A.length (fixedSize A.length L p q) ∧
      (∀ t, Limited A.length 1 (F.column t)) ∧
      A.Admits G π i j p q L x F x.stock y.stock z ∧
      ∀ X Y v, A.Admits G π i j p q L x F X Y v →
        ∃ w, Run G (atStock x X) w (atStock y Y)

end VASS.Ordinary.Raw.Reward.Layers.Tape
