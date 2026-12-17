import Statements.Inventory
import Statements.Rounding
import Statements.DeepSplit

/-! Single-visit realization, TQ §3 and ST §2. A closed access and
a closed gain are given at each port, the latter in the corresponding
orientation. Counts range over a complete list of simple cycles. -/

namespace VASS.Ordinary.Raw

open Rounding

variable {d p q b t : ℕ} {I : Type} [Fintype I] {C : I → List (Arc d)}
    {G W T w u v : List (Arc d)} {x y z : Config d} {n m : I → ℕ} {S : Finset (Fin d)}

structure Catalogue (G : List (Arc d)) (C : I → List (Arc d)) : Prop where
  simple : ∀ i, SimpleCycle G (C i)
  covers : ∀ c, SimpleCycle G c → ∃ i, C i = c

structure End (d : ℕ) where
  access : List (Arc d)
  gain : List (Arc d)
  small : Finset (Fin d)

structure Prepared (G : List (Arc d)) (S : Finset (Fin d)) (p b : ℕ) (A : End d) : Prop where
  access : Walk G p A.access p
  gain : Walk G p A.gain p
  first : A.access.length ≤ b
  second : A.gain.length ≤ b
  live : A.small ⊆ S
  grows : ∀ i ∈ A.small, 1 ≤ effect A.gain i

/-- The access must be legal and pay for one copy of the gain on
the small sites. This requirement is independent of the size bound
on the access word itself. -/
def Affordable (G : List (Arc d)) (S : Finset (Fin d)) (x : Config d) (A : End d) :=
  (∀ i ∉ S, Floor G x i) ∧
  Legal S (fun i => x.stock i) A.access ∧
  Legal A.small (fun i => (x.stock i : ℤ) + effect A.access i) A.gain

def depthFactor (b : ℕ) := 6*b*b
def endFactor (b : ℕ) := b + depthFactor b * b
def markFactor (b : ℕ) := 2*endFactor b + b + endFactor b*b + depthFactor b

def Marks (S : Finset (Fin d)) (x : Config d) (A : End d) (m : ℕ) :=
  ∀ i ∈ S, i ∉ A.small → m ≤ x.stock i

def Balance (C : I → List (Arc d)) (W : List (Arc d)) (x y : Config d) (n : I → ℕ) :=
  ∀ i, (y.stock i : ℤ) = x.stock i + volume C n i + effect W i

def lengthBound (b t : ℕ) := t * (2*endFactor b + b) + t*t*b + b

def Realization : Prop :=
  ∀ {d : ℕ} {I : Type} [Fintype I] (G : List (Arc d)) (x y : Config d)
    (S : Finset (Fin d)) (A B : End d) (C : I → List (Arc d)) (T W : List (Arc d))
    (b t : ℕ) (n : I → ℕ),
    0 < t → BoundUpdates G b → Catalogue G C → single C ≤ b →
    Tour G x.pc T → T.length ≤ b → Walk G x.pc W y.pc → W.length ≤ b →
    Prepared G S x.pc b A → Prepared (back G) S y.pc b B →
    Affordable G S x A → Affordable (back G) S y B →
    let m := t * markFactor b
    Marks S x A m → Marks S y B m → (∀ i, m ≤ n i) → (∀ i, n i ≤ t*t) →
    Balance C W x y n →
    ∃ w, Run G x w y ∧ w.length ≤ lengthBound b t

end VASS.Ordinary.Raw
