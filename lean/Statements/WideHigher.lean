import Statements.ReadingWidth

/-! Retain the small-space bound available at the source of every
long prescribed graph. At maximal after-rank only a wide pair at
one and the same control remains. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

structure GoodOrigin (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
    (A : Chunk d) (n L r B : ℕ) : Prop where
  origin : Origin G H J A n L r B
  letters : 2*r < dimension H → ∃ P, P ≤ n ∧ P ≤ L ∧ Alphabet G P
  small : n < G.length → 2*r < dimension H → SmallSpace H L
  positive : n < G.length → 2*r < dimension H → Linear.Grouping.Positive H

def GoodRequests : Prop :=
  ∀ b, ∃ c g, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A : Chunk d) (n L r s h U : ℕ),
    3 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → elementary b (L+s) < h →
    GoodOrigin G H J A n L r (elementary b (L+s)) → HardPiece G H J A n L r s h U →
    Priced G J A n L r s h U c g

inductive WideCase (G : List (Arc d)) (H : Space d) (A : Chunk d)
    (n r e : ℕ) : Prop where
  | short : G.length ≤ n → WideCase G H A n r e
  | lower : n < G.length → rankOn H A.after + 4 ≤ r → WideCase G H A n r e
  | wide : n < G.length → rankOn H A.after + 3 = r →
      WidePair A (elementary e n) → WideCase G H A n r e

def WideHigher (e : ℕ) : Prop :=
  ∀ b, ∃ c g, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (A : Chunk d) (n L r s h U : ℕ),
    4 ≤ r → d ≤ n → d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    Supported J H → Responsive J H → elementary b (L+s) < h →
    GoodOrigin G H J A n L r (elementary b (L+s)) → HardPiece G H J A n L r s h U →
    Resistant G J A L r s h → WideCase G H A n r e →
    Priced G J A n L r s h U c g

end VASS.Ordinary.Raw.Terminal.Outer
