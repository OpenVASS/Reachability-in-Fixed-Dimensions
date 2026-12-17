import Statements.Minors

/-!
The columns may belong to different visits. A coordinate minor of the
basis gives one common modulus. Corrections are signed integers and can
affect the marking between visits.
-/

namespace VASS.Linear

variable {I J : Type} {h : ℕ}

def columnSpace (A : J → I → ℤ) : Submodule ℚ (J → ℚ) :=
  Submodule.span ℚ (Set.range fun i j => (A j i : ℚ))

def InSpace (A : J → I → ℤ) (w : J → ℤ) :=
  (fun j => (w j : ℚ)) ∈ columnSpace A

def columns (A : J → I → ℤ) (c : Fin h → I) (j : J) (k : Fin h) := A j (c k)

def modulus (B : J → Fin h → ℤ) (r : Fin h → J) := (square B r id).det.natAbs

def SelectBasis : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : J → I → ℤ),
    ∃ (h : ℕ) (r : Fin h → J) (c : Fin h → I),
      0 < modulus (columns A c) r ∧ Function.Injective r ∧ Function.Injective c ∧
      h ≤ Fintype.card J ∧ h ≤ Fintype.card I ∧
      columnSpace (columns A c) = columnSpace A

def correctionSize (h δ W D : ℕ) := h * (δ * (W / D))

def LatticeCorrection : Prop :=
  ∀ {J : Type} {h : ℕ} (B : J → Fin h → ℤ) (r : Fin h → J)
    (δ W : ℕ) (w : J → ℤ),
    let D := modulus B r
    0 < D → MinorBound B δ → InSpace B w →
    (∀ j, (D : ℤ) ∣ w j) → (∀ j, (w j).natAbs ≤ W) →
    ∃ z : Fin h → ℤ,
      (∀ j, ∑ i, B j i * z i = w j) ∧
      (∀ i, (z i).natAbs ≤ correctionSize h δ W D)

/-- Balanced total displacement with arbitrary intermediate cuts.
Only basis counts change. Cumulative errors on any subset of columns
are bounded independently of the number of non-basis columns. -/
def CorrectCounts : Prop :=
  ∀ {I J : Type} [Fintype I] {h : ℕ} (A : J → I → ℤ)
    (r : Fin h → J) (c : Fin h → I) (δ W : ℕ) (w : J → ℤ) (n : I → ℕ),
    let B := columns A c
    let D := modulus B r
    let K := correctionSize h δ W D
    0 < D → MinorBound A δ → InSpace B w →
    (∀ j, (D : ℤ) ∣ w j) → (∀ j, (w j).natAbs ≤ W) →
    (∀ i, K ≤ n (c i)) →
    ∃ m : I → ℕ,
      (∀ i, (∀ k, c k ≠ i) → m i = n i) ∧
      (∀ i, ((m i : ℤ) - n i).natAbs ≤ K) ∧
      (∀ j, read (A j) m = read (A j) n + w j) ∧
      (∀ j (S : Finset I),
        (∑ i ∈ S, A j i * ((m i : ℤ) - n i)).natAbs ≤ h * (δ * K))

end VASS.Linear
