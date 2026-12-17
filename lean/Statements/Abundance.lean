import Statements.Preparation
import Statements.StrictSystem

/-! Large counts for all columns, or a bounded price on the old
inventory. This is the facet test of TQ §3 with an explicit integral
substitution. A negative multiplicity change may only be assigned
to a column already present in sufficient quantity. -/

namespace VASS.Linear

def marginSize (d m M : ℕ) :=
  let R := box (m+m+m+1) (d+m) (M+1)
  let D := dualSize (m+m) d m (M+1)
  R + D + m*(d*(D*M)*R)

def MarginAlternative : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ)
    (M t : ℕ) (x : I → ℕ), Fits M A →
    let B := marginSize (Fintype.card J) (Fintype.card I) M
    (∃ y : I → ℕ, (∀ j, read (A j) y = read (A j) x) ∧
      ∀ i, t ≤ y i ∧ y i ≤ x i + t*B ∧ x i ≤ y i + t*B) ∨
    ∃ f : J → ℤ, (∀ j, (f j).natAbs ≤ B) ∧
      let c := fun i => ∑ j, f j * A j i
      (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧ read c x ≤ (t*B : ℕ)

end VASS.Linear

namespace VASS.Ordinary.Raw

variable {d : ℕ}

def LowCost (G w : List (Arc d)) (f : Row d) (B : ℕ) :=
  CycleNonnegative G f ∧ (∃ c, SimpleCycle G c ∧ 0 < cost f c) ∧
  ∀ u v, w = u ++ v → (cost f u).natAbs ≤ B

/-- The margins can be achieved by changing the inventory in the
linear description. No rearrangement of the old walk is required. -/
def Abundance : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (x y : Config d) (w : List (Arc d))
    (L t : ℕ), d ≤ L → G.length ≤ L → BoundUpdates G L → Run G x w y →
    let b := elementary c L
    (∃ (m : ℕ) (C : Fin m → List (Arc d)) (W : List (Arc d)) (n : Fin m → ℕ),
      Catalogue G C ∧ m ≤ b ∧ Rounding.single C ≤ b ∧
      Walk G x.pc W y.pc ∧ W.length ≤ L ∧ Balance C W x y n ∧ ∀ i, t ≤ n i) ∨
    ∃ f, (∀ i, (f i).natAbs ≤ b) ∧ LowCost G w f ((t+1)*b)

end VASS.Ordinary.Raw
