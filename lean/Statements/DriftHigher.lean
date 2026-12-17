import Statements.OneWay

/-! In a graph of upper rank, retaining a single independent reading
at excess one has two consequences. Every small support contains a
large one-way drift, and cancellation requires distinct components.
Both thresholds are uniform in the initial input size. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

structure DriftCase (G : List (Arc d)) (H : Space d) (A : Chunk d)
    (n r a e : ℕ) : Prop where
  wide : WideCase G H A n r e
  drift : BoundUpdates G n → rankOn H A.after ≤ 1 →
    rankOn (silentSpace H A.after) A.waiting = r+1 →
    ∀ K, Reads G A K → K.length ≤ n + elementary a n →
      ∀ i ∈ A.after, Drift A i (elementary e n)
  separate : 2*r < dimension H → rankOn H A.after ≤ 1 →
    rankOn (silentSpace H A.after) A.waiting = r+1 →
    Cancels A.word A.after → ¬ReachControl A.word A.finish.pc A.start.pc

def DriftHigher (a e : ℕ) : Prop :=
  ∀ b, ∃ c g, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A : Chunk d) (n L r s h U : ℕ),
    4 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → elementary b (L+s) < h →
    GoodOrigin G H J A n L r (elementary b (L+s)) → HardPiece G H J A n L r s h U →
    Resistant G J A L r s h → DriftCase G H A n r a e →
    Priced G J A n L r s h U c g

end VASS.Ordinary.Raw.Terminal.Outer
