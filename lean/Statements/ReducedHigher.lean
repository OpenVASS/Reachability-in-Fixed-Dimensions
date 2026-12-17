import Statements.KernelRoom

/-! Uniform residual requests. At the largest possible after-rank, a
long graph has either a cancelling pair at a visited control or a
deficient actual projection without a bound on the prescribed space.
All surviving supports fail the planar and crossing tests. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

structure Resistant (G : List (Arc d)) (J : Finset (Fin d)) (A : Chunk d)
    (L r s h : ℕ) : Prop where
  tests : ∀ K, Reads G A K →
    ¬Compressible (silentSpace (cycleSpace K) A.waiting) (J \ A.waiting)
  silent : ∀ K, Reads G A K → 3 ≤ dimension (silentSpace (cycleSpace K) A.waiting)
  noCut : ∀ K, Reads G A K → ¬Crosses K (cycleSpace K) A r (s+L) h

def Cancels (G : List (Arc d)) (D : Finset (Fin d)) :=
  ∃ p u v, Walk G p u p ∧ Walk G p v p ∧ Restores D (u++v) ∧ ¬Restores D u

inductive Remainder (G : List (Arc d)) (H : Space d) (A : Chunk d)
    (n L r : ℕ) : Prop where
  | short : G.length ≤ n → Remainder G H A n L r
  | lower : n < G.length → rankOn H A.after + 4 ≤ r → Remainder G H A n L r
  | mixed : n < G.length → rankOn H A.after + 3 = r →
      Cancels A.word A.after → Remainder G H A n L r
  | deficient : n < G.length → rankOn H A.after + 3 = r →
      NoOpposite A.word A.after → ¬SmallSpace H L →
      rankOn (cycleSpace G) A.after + 4 ≤ r → Remainder G H A n L r

def ReducedHigher : Prop :=
  ∀ b, ∃ c g, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A : Chunk d) (n L r s h U : ℕ),
    4 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → elementary b (L+s) < h →
    Origin G H J A n L r (elementary b (L+s)) → HardPiece G H J A n L r s h U →
    Resistant G J A L r s h → Remainder G H A n L r →
    Priced G J A n L r s h U c g

end VASS.Ordinary.Raw.Terminal.Outer
