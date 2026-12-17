import Statements.LogTraversal
import Statements.LinearMargin

/-! Cost of the two preparations and of all tours in simple
cycle counts. Both constraints are linear in the endpoint stocks
and counts. Only the lower bound on counts depends on R. -/

namespace VASS.Ordinary.Raw.Logarithmic

open Rounding Chain

variable {d : ℕ} {I : Type} [Fintype I]

def scale (k : ℕ) := k + carrierBound k

def overhead (k b U : ℕ) := 1 + U*(2*(endFactor b*k))

def rate (k b U : ℕ) :=
  2*endFactor b + 2*((k+3)*Dyadic.grain k (4*U))*k + 1

def Eligible (G : List (Arc d)) (x y : Stocking d) (i : Fin d)
    (C : I → List (Arc d)) (n : I → ℕ) (k b U R : ℕ) :=
  (∀ a, (R+1)*rate k b U ≤ n a) ∧
  ∀ l, BothSigns G l → l ≠ i →
    total C n + overhead k b U ≤ U*(x l + y l)

def Inventory : Prop :=
  ∀ {d : ℕ} {I : Type} [Fintype I] (G : List (Arc d)) (x y : Config d)
    (S : Finset (Fin d)) (i : Fin d) (A E : End d) (C : I → List (Arc d))
    (T W : List (Arc d)) (n : I → ℕ) (k b U R : ℕ),
    0 < k → k ≤ b → G.length ≤ k → BoundUpdates G k → Catalogue G C → single C ≤ k →
    Tour G x.pc T → T.length ≤ k → Walk G x.pc W y.pc → W.length ≤ k →
    Prepared G S x.pc b A → Prepared (back G) S y.pc b E →
    Affordable G S x A → Affordable (back G) S y E →
    Marks S x A (markFactor b) → Marks S y E (markFactor b) →
    let K := scale k
    Dyadic.reserve K (4*U) ≤ depthFactor b → Balance C W x y n →
    Eligible G x.stock y.stock i C n K b U R → Linear.Bounded (portLimit R) n →
    ∃ w, Run G x w y

def size (B k b U : ℕ) := 1+2*B+k+U+rate k b U+overhead k b U

def Encoding : Prop :=
  ∀ {d : ℕ} (P : Sheet d) (G : List (Arc d)) (x y : Stocking d)
    (i : Fin d) (C : Fin P.count → List (Arc d)) (n : Fin P.count → ℕ)
    (B k b U R : ℕ), 0 < B → d ≤ B → P.Size B → single C ≤ k →
    P.Equations x y n → Eligible G x y i C n k b U R →
    ∃ A : Model d, A.Local x y (B+size B k b U) R ∧
      ∀ v, A.Same v → Linear.Bounded (portLimit R) v →
        ∃ r, P.Equations (A.input v) (A.output v) r ∧
          Eligible G (A.input v) (A.output v) i C r k b U R ∧
          Linear.Bounded (portLimit R) r

end VASS.Ordinary.Raw.Logarithmic
