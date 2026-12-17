import Statements.Return

/-! TQ Appendix A.2 with integral blocks and a common multiplier.
S contains the guarded counters, C also includes any further
coordinates required to have zero displacement. -/

namespace VASS.Ordinary.Travel

variable {d : ℕ}

def pieceSize (d L V M : ℕ) := blockSize d (liftSize d L V M) V

def coverSize (d L V M : ℕ) :=
  (2*endSize d L V M+1) * (liftSize d L V M * pieceSize d L V M)

def repeats (d L V M E : ℕ) := E * coverSize d L V M + 1

def roundSize (d L V M E : ℕ) :=
  coverSize d L V M + repeats d L V M E * pieceSize d L V M

def rounds (d L V M E : ℕ) := V * roundSize d L V M E + 1

def multiplier (d L V M E : ℕ) := rounds d L V M E * repeats d L V M E

def returnSize (d L V M E : ℕ) := rounds d L V M E * roundSize d L V M E

def cutoff (d L V M E : ℕ) := V * returnSize d L V M E

structure Return (G : List (Arc d)) (S C : Finset (Fin d)) (x : Row d)
    (p : ℕ) (w : List (Arc d)) : Prop where
  trace : Walk G p w p
  legal : Legal S x w
  zero : Restores C w

def ApproximateReturn : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (p : ℕ) (w : List (Arc d))
    (S C : Finset (Fin d)) (x : Row d) (L V M E : ℕ),
    G.length ≤ L → BoundUpdates G V → S ⊆ C → Return G S C x p w →
    (∀ i ∈ S, x i ≤ M ∨ (cutoff d L V M E : ℤ) ≤ x i) →
    let k := multiplier d L V M E
    0 < k ∧ ∃ (bs : List (List (Arc d))) (r : List (Arc d)),
      w.Perm bs.flatten ∧ E * r.length ≤ k ∧ r ⊆ w ∧ Restores C r ∧
      ∀ b ∈ bs, Block w C (pieceSize d L V M) b ∧
        ∃ v, Return G S C x p v ∧ v.length ≤ returnSize d L V M E ∧
          v.Perm (copies b k ++ r)

end VASS.Ordinary.Travel
