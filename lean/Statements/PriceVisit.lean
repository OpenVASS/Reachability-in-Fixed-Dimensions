import Statements.Ordered
import Statements.Store

/-! Interpretation of the ordered-price report on the designated
walk in a visit. A column may be a positive multiple of its cycle
effect. The designated multiplicities may be fractional. -/

namespace VASS.Ordinary

open Linear Linear.Ordered

variable {d s c : ℕ}

def CoversCycles (G : List (Arc d)) (A : Fin c → Fin d → ℤ) (D : ℕ) :=
  ∀ u, SimpleCycle G u → ∃ a, ∀ i, A a i = (D : ℤ)*effect u i

def Erased (G w : List (Arc d)) (b : Fin d → ℝ) :=
  ∃ (r : List (Arc d)) (cs : List (List (Arc d))), w.Perm (r ++ cs.flatten) ∧ r ⊆ G ∧ r.length ≤ G.length ∧
    (∀ u ∈ cs, SimpleCycle G u) ∧ ∀ i, b i = (effect cs.flatten i : ℝ)

def OldCounts : Prop :=
  ∀ {d c : ℕ} (G w : List (Arc d)) (p q : ℕ) (A : Fin c → Fin d → ℤ) (D : ℕ),
    Walk G p w q → 0 < D → CoversCycles G A D →
    ∃ n : Fin c → ℕ, Erased G w
      (fun i => ∑ a, ((n a : ℝ)/D) * (A a i : ℝ))

def visitBox (d N V E q m : ℕ) := q + d*(N*E) + q + 2*(m*(d*(N*V)))

def PriceVisit : Prop :=
  ∀ {d s c : ℕ} (P : Interval d s c) (rows : Fin s → Fin d → ℤ)
    (N : ℕ) (Q : ℝ) (k : Fin s) (G w : List (Arc d)) (x y : Config d)
    (V D E q : ℕ),
    Report P rows N Q → Run G x w y →
    (∀ a ∈ G, ∀ j, (a.change j).natAbs ≤ V) →
    0 < D → CoversCycles G (P.column k) D → Erased G w (P.gain k) →
    (∀ i, |(x.stock i : ℝ) - P.stock k i| ≤ (E : ℝ)) → Q ≤ (q : ℝ) →
    CycleNonnegative G (rows k) ∧ Store.InBox G (rows k)
      (visitBox d N V E q G.length) x w

end VASS.Ordinary
