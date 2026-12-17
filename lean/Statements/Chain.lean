import Statements.Central
import Statements.Rounding

/-! From a simultaneous correction to an enabled chain of visits.
The provisional data consist of stocks at boundaries, simple cycles,
closed tours, connecting paths, and fixed bridges. Individual cycle
counts are assigned to their own visits. -/

namespace VASS.Ordinary.Central

open Linear Rounding

variable {d : ℕ} {I : Type}

def matrix (C : I → List (Arc d)) (j : Fin d) (i : I) := effect (C i) j

def displacement (C : I → List (Arc d)) (n : I → ℕ) (S : Finset I) (j : Fin d) :=
  ∑ i ∈ S, matrix C j i * (n i : ℤ)

def edges (C : I → List (Arc d)) (n : I → ℕ) (S : Finset I) :=
  ∑ i ∈ S, n i * (C i).length

def inactive (C : I → List (Arc d)) (j : Fin d) := ∀ i, matrix C j i = 0

def travel (p : ℕ) (T W : List (Arc d)) := (List.replicate p T).flatten ++ W

def need (V p K : ℕ) (T W : List (Arc d)) (C : I → List (Arc d)) (n : I → ℕ)
    (S : Finset I) :=
  reserve V p T W (fun i : S => C i.val) (fun i => n i.val + K)

/-- The indices of a plan are the spent columns, the travel word without
the cycle insertions, and the provisional endpoint. E is the possible
stock loss at a boundary. K is the maximum increase in one count. -/
inductive Plan [DecidableEq I] (G : List (Arc d)) (x : Config d)
    (C : I → List (Arc d)) (n : I → ℕ) (V K E : ℕ) :
    Finset I → List (Arc d) → Config d → Prop
  | start : Plan G x C n V K E ∅ [] x
  | bridge {S v z w y} :
      Plan G x C n V K E S v z → Run G z w y →
      (∀ j, inactive C j ∨ E + w.length*V ≤ z.stock j) →
      Plan G x C n V K E S (v ++ w) y
  | visit {S v z y H T W p} (U : Finset I) :
      Plan G x C n V K E S v z → Disjoint S U → H ⊆ G →
      0 < p → Tour H z.pc T → Walk H z.pc W y.pc →
      (∀ i ∈ U, SimpleCycle H (C i)) →
      (∀ j, (y.stock j : ℤ) = z.stock j + effect (travel p T W) j + displacement C n U j) →
      (∀ j, (inactive C j ∧ Floor H z j) ∨
        E + need V p K T W C n U ≤ min (z.stock j) (y.stock j)) →
      Plan G x C n V K E (S ∪ U) (v ++ travel p T W) y

/-- The corrected terminal marking y is prescribed independently of
the provisional marking z. No assumption of an enabled run to y occurs. -/
def Restore : Prop :=
  ∀ {d : ℕ} {I : Type} [Fintype I] [DecidableEq I] (G : List (Arc d))
    (C : I → List (Arc d)) (V : ℕ),
    (∀ a ∈ G, ∀ j, (a.change j).natAbs ≤ V) → (∀ i, SimpleCycle G (C i)) →
    let A := matrix C
    let δ := minorSize d (G.length*V)
    ∃ (h : ℕ) (r : Fin h → Fin d) (c : Fin h → I),
      let B := columns A c
      let D := modulus B r
      h ≤ d ∧ Function.Injective c ∧ columnSpace B = columnSpace A ∧ 0 < D ∧ D ≤ δ ∧
      ∀ (x y z : Config d) (u v : List (Arc d)) (n : I → ℕ) (W : ℕ),
        let t := fun j => (y.stock j : ℤ) - x.stock j
        let K := correctionSize h δ W D
        let E := h * (δ * K)
        let old := fun i => D*n i
        Plan G x C old V K E Finset.univ v z → z.pc = y.pc →
        Parallel A u v → InSpace A (fun j => t j - effect u j) →
        (∀ j, effect v j ≡ t j [ZMOD (D : ℤ)]) →
        (∀ j, ((y.stock j : ℤ) - z.stock j).natAbs ≤ W) →
        (∀ k, K ≤ old (c k)) →
        ∃ w, Run G x w y ∧ w.length ≤ v.length + edges C (fun i => old i + K) Finset.univ

end VASS.Ordinary.Central
