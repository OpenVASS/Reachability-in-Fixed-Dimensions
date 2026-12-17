import Statements.Paths

/-!
Cumulative proportional rounding over repeated tours of a visit.
The last path may change the control. A coordinate may be protected
by a potential floor instead of a large stock at the two ends.
-/

namespace VASS.Ordinary

variable {d : ℕ} {I : Type} [Fintype I]

def Tour (G : List (Arc d)) (p : ℕ) (w : List (Arc d)) :=
  Walk G p w p ∧ G ⊆ w

def Floor (G : List (Arc d)) (x : Config d) (j : Fin d) :=
  ∀ q w, Walk G x.pc w q → 0 ≤ (x.stock j : ℤ) + effect w j

def PotentialFloor : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (x : Config d) (j : Fin d),
    (∀ c, SimpleCycle G c → effect c j = 0) →
    (∀ q, ReachControl G x.pc q → ReachControl G q x.pc ∧
      ∃ u, Walk G x.pc u q ∧ 0 ≤ (x.stock j : ℤ) + effect u j) →
    Floor G x j

namespace Rounding

def amount (p n k : ℕ) := k*n / p

def batch (p n k : ℕ) := amount p n (k+1) - amount p n k

def total (C : I → List (Arc d)) (n : I → ℕ) := ∑ i, n i * (C i).length

def single (C : I → List (Arc d)) := ∑ i, (C i).length

def volume (C : I → List (Arc d)) (n : I → ℕ) (j : Fin d) :=
  ∑ i, (n i : ℤ) * effect (C i) j

def reserve (V p : ℕ) (T W : List (Arc d)) (C : I → List (Arc d)) (n : I → ℕ) :=
  (T.length + total C n / p + 2*single C + 2*W.length) * V

def BatchBound : Prop :=
  ∀ {d : ℕ} {I : Type} [Fintype I] (p k : ℕ) (C : I → List (Arc d)) (n : I → ℕ),
    0 < p → total C (fun i => batch p (n i) k) ≤ total C n / p + single C

def Interpolation : Prop :=
  ∀ {d : ℕ} {I : Type} [Fintype I] (p k V : ℕ) (C : I → List (Arc d))
    (n : I → ℕ) (j : Fin d), 0 < p →
    (∀ i, (effect (C i) j).natAbs ≤ (C i).length * V) →
    ((p : ℤ) * volume C (fun i => amount p (n i) k) j - (k : ℤ) * volume C n j).natAbs
      ≤ p * (single C * V)

/-- A run using the prescribed total effect, with exact total length.
No enlargement of the endpoint vector is allowed. -/
def GuardedVisit : Prop :=
  ∀ {d : ℕ} {I : Type} [Fintype I] (G : List (Arc d)) (x y : Config d)
    (T W : List (Arc d)) (C : I → List (Arc d)) (n : I → ℕ) (p V : ℕ),
    0 < p → Tour G x.pc T → Walk G x.pc W y.pc →
    (∀ i, SimpleCycle G (C i)) →
    (∀ a ∈ G, ∀ j, (a.change j).natAbs ≤ V) →
    (∀ j, (y.stock j : ℤ) = x.stock j + (p : ℤ)*effect T j + volume C n j + effect W j) →
    (∀ j, Floor G x j ∨ reserve V p T W C n ≤ min (x.stock j) (y.stock j)) →
    ∃ w, Run G x w y ∧ w.length = p*T.length + total C n + W.length

end Rounding

end VASS.Ordinary
