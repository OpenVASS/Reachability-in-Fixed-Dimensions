import Statements.Trim

/-! A short loop takes the large part of the displacement.
The unremoved counts are linear in the price plus the absolute
stride. Losing coordinates keep that scale in reserve. -/

namespace VASS.Ordinary.Raw.Reward

open Rounding
variable {d : ℕ}

def width (J : Journey d) (π : Price d) (i : Fin d) :=
  π.total J.start J.finish + (effect J.word i).natAbs

def Keeps (x y : Config d) (z : Row d) (P X : ℕ) :=
  ∀ l, z l < 0 → P = 0 ∨
    (y.stock l : ℤ) + 2*(X : ℤ) ≤ (x.stock l : ℤ) + (P : ℤ)*z l

def Peel : Prop :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (π : Price d) (i j k : Fin d) (σ : ℤ)
    (p : ℕ) (w u : List (Arc d)) (L F q : ℕ), 0 < L → d ≤ L → Served L J →
    Sector J π i j k σ F L →
    Loop (unpaid π J.graph) i k σ p w → w.length ≤ L →
    Walk J.graph J.start.pc u J.start.pc →
    0 < q → (u.length+q)*L < π.total J.start J.finish →
    let X := width J π i
    ∃ (m : ℕ) (C : Fin m → List (Arc d)) (W : List (Arc d)) (P : ℕ) (n : Fin m → ℕ),
      Catalogue J.graph C ∧ m ≤ L ∧ single C ≤ L ∧
      Walk J.graph J.start.pc W J.finish.pc ∧ W.length ≤ L ∧
      Keeps J.start J.finish (effect w) P X ∧
      (∀ t, q ≤ n t ∧ n t ≤ X*elementary c L) ∧
      ∀ l, (J.finish.stock l : ℤ) = J.start.stock l + effect u l +
        (P : ℤ)*effect w l + volume C n l + effect W l

end VASS.Ordinary.Raw.Reward
