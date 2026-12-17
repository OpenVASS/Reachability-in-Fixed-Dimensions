import Statements.PositionCharge

/-! WA E.4–E.5 for additional variables. Different labels with the
same integral observation column can be treated together. No bound
on the label type, or on the number of distinct labels, is needed. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

variable {I U : Type}

def columns (j L : ℕ) := (2*L+1)^j

def col (A : I → U → ℤ) (a : U) (i : I) := A i a

def total (b : List (I → ℤ)) (i : I) := (b.map fun c => c i).sum

structure Extras [Fintype I] (A : I → U → ℤ) (w : List U) (L N : ℕ)
    (b : List (I → ℤ)) : Prop where
  bounded : ∀ c ∈ b, ∀ i, (c i).natAbs ≤ L
  length : b.length ≤ w.length
  cost : w.length - b.length ≤ columns (Fintype.card I) L * N
  error : ∀ i, ((w.map (A i)).sum - total b i).natAbs ≤ L * (w.length - b.length)
  use : ∀ f : List (I → ℤ), f.length ≤ N → f ⊆ b →
    ∃ y z : List U, (y ++ z).Perm w ∧ z.length = f.length ∧ ∀ i, (z.map (A i)).sum = total f i

def ExtraSupply : Prop :=
  ∀ {I U : Type} [Fintype I] (A : I → U → ℤ) (w : List U) (L N : ℕ),
    (∀ i u, u ∈ w → (A i u).natAbs ≤ L) → ∃ b, Extras A w L N b

end VASS.Ordinary.Travel.Pricing.Tiles
