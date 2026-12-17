import Statements.Raw
import Statements.Supply

/-! Uniform preparation of the two ports of a strongly connected
visit. The marked coordinates are selected using the designation.
Only the failed branch may use the threshold T in its size bound. -/

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

def Limited (G : List (Arc d)) (x : Config d) (w : List (Arc d))
    (i : Fin d) (B : ℕ) :=
  ∀ u v z, w = u ++ v → Run G x u z → z.stock i ≤ B

def Port (G : List (Arc d)) (S : Finset (Fin d)) (x : Config d) (b t : ℕ) :=
  ∃ A, Prepared G S x.pc b A ∧ Affordable G S x A ∧ Marks S x A t

def Preparation : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (x y : Config d) (w : List (Arc d))
    (S : Finset (Fin d)) (L T : ℕ), d ≤ L → G.length ≤ L → BoundUpdates G L →
    (Instance.mk x y G).stronglyConnected → Run G x w y →
    (∀ i ∉ S, Floor G x i) → (∀ i ∉ S, Floor (back G) y i) →
    let b := elementary c L
    (∃ i ∈ S, Limited G x w i ((T+1)*b)) ∨
    (Port G S x b T ∧ Port (back G) S y b T)

end VASS.Ordinary.Raw
