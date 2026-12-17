import Statements.Pool

/-! Executing a simultaneous position at integer scale t*K using
a fixed residue modulus D. The two estimates bound error at the
end and loss below the lesser of the two planned endpoints. -/

namespace VASS.Ordinary.Travel

open Finset

variable {d n : ℕ}

def Pool.move (P : Pool d n) (a : Fin n → ℕ) (D : ℕ) : Row d :=
  fun i => D * ∑ z, (a z : ℤ)*P.column z i

def deviation (t K D M V E : ℕ) := (t*K)*(D*M)*V/E

structure Playback (G : List (Arc d)) (S : Finset (Fin d)) (p : ℕ) (x : Row d)
    (z : Row d) (T D A B N : ℕ) (w : List (Arc d)) : Prop where
  paid : Return G S S x p w
  length : w.length ≤ N
  residue : ∀ i, (D : ℤ) ∣ effect w i
  error : ∀ i, (effect w i - T*z i).natAbs ≤ A
  guard : ∀ u v, w = u ++ v → ∀ i, min 0 (T*z i) ≤ effect u i + B

def PlayRule : Prop :=
  ∀ {d n : ℕ} (G : List (Arc d)) (S : Finset (Fin d)) (p : ℕ) (x : Row d)
    (P : Pool d n) (B V K U E t D M : ℕ) (a : Fin n → ℕ),
    BoundUpdates G V → 0 < E → (∀ i ∈ S, 0 ≤ x i) →
    P.Valid G S p x B V K U E → (∑ i, a i) ≤ M →
    let A := deviation t K D M V E
    ∃ w, Playback G S p (clipped x (V*U)) (P.move a D) (t*K) D
      A (A+M*U*V) (t*D*(M*U)) w

end VASS.Ordinary.Travel
