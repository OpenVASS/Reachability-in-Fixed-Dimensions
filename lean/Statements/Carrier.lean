import Statements.Mixed

/-! A repeated tour protecting one distinguished coordinate.
Within each batch it loses a bounded amount below the lower of
its two endpoint readings. The number of insertions is arbitrary. -/

namespace VASS.Ordinary.Raw

open Rounding

variable {d : ℕ} {I : Type} [Fintype I]

def Cushioned (i : Fin d) (w : List (Arc d)) (B : ℕ) :=
  ∀ u v, w = u ++ v → -(B : ℤ) ≤ effect u i ∨ effect v i ≤ B

structure Carrier (G : List (Arc d)) (p : ℕ) (i : Fin d) (C : I → List (Arc d))
    (T : List (Arc d)) (B : ℕ) : Prop where
  tour : Tour G p T
  length : T.length ≤ B
  drift : BothSigns G i → effect T i = 0
  batch : ∀ n : I → ℕ, ∃ w, Walk G p w p ∧ w.length = T.length + total C n ∧
    (∀ j, effect w j = effect T j + volume C n j) ∧ Cushioned i w B

def carrierBound (k : ℕ) :=
  let h := k + 2*(k*k*k)
  2*h + (h+k)*k

def ProtectedTour : Prop :=
  ∀ {d : ℕ} {I : Type} [Fintype I] (G T : List (Arc d)) (p k : ℕ) (i : Fin d)
    (C : I → List (Arc d)), G.length ≤ k → BoundUpdates G k →
    Tour G p T → T.length ≤ k → (∀ l, SimpleCycle G (C l)) → single C ≤ k →
      ∃ W, Carrier G p i C W (carrierBound k)

end VASS.Ordinary.Raw
