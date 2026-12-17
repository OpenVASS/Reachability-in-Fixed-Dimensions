import Statements.HighTravel

/-! The comparison for TQ A.4 and fixed-direction access, Section 3.
The initial cap is independent of the original marking. Both the
comparison and the shorter travel use the same set of guarded sites. -/

namespace VASS.Ordinary.Travel

variable {d : ℕ}

def clip (x : Row d) (A : ℕ) : Row d := fun i => min (x i) (A : ℤ)

structure Meets (S I : Finset (Fin d)) (x b : Row d) (R : ℕ) (w : List (Arc d)) : Prop where
  legal : Legal S x w
  small : ∀ i ∈ S, b i ≤ x i + effect w i
  large : ∀ i ∈ I, (R : ℤ) ≤ x i + effect w i

structure Capped (G : List (Arc d)) (p q : ℕ) (S I : Finset (Fin d)) (x b g : Row d)
    (T K A : ℕ) : Prop where
  direction : Direction G S I g K
  travel : ∀ R ≤ T, ∃ w, Walk G p w q ∧ Meets S I (clip x A) b R w ∧ Meter g w R K A

structure Comparison (G : List (Arc d)) (p q : ℕ) (S I : Finset (Fin d)) (x b : Row d)
    (w : List (Arc d)) (H : ℕ) : Prop where
  walk : Walk G p w q
  legal : Legal S x w
  small : ∀ i ∈ S, b i ≤ x i + effect w i
  inside : I ⊆ S
  hits : ∀ i ∈ I, Reaches x w i H

/-- Storing an unrequested bounded coordinate permits its guard to
be dropped. The endpoints of the product remember both readings. -/
def StoredGuard : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p q B H : ℕ) (S I : Finset (Fin d))
    (x b : Row d) (w : List (Arc d)) (i : Fin d),
    Comparison G p q S I x b w H → i ∈ S → i ∉ I → Below {i} x w B →
    let P := Store.product G (Eliminate.unit i) B
    let r := Store.pack B p (x i - B)
    let s := Store.pack B q (x i - B + effect w i)
    ∃ u, Comparison P r s (S.erase i) I x b u H ∧
      ∀ g T K A, Capped P r s (S.erase i) I x b g T K A →
        g i = 0 ∧ Capped G p q S I x b g T K (A+B)

end VASS.Ordinary.Travel
