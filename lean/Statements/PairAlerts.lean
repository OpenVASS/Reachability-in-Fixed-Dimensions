import Statements.PairSpare
import Statements.SpareWord

/-! At an unresolved cut the later visits contain every letter of
the remaining word. The first of them has passed the peak test.
The exceptional piece belongs to the prefix before this visit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n t p q k : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {D : Finset (Fin d)} {x y c : Stock d} {μ R : ℕ → ℕ}
  {cs ds us vs es : List (Visit d P)} {Ω Ω' : Finset (Letter d P)}

def RaisedFailure (G : List (Arc d)) (A : Chunk d) (H : Space d) (D : Finset (Fin d))
    (t L : ℕ) (x : Stock d) (cs : List (Visit d P)) (b : ℕ)
    (μ R : ℕ → ℕ) (p q k : ℕ) (Ω : Finset (Letter d P)) :=
  ∃ es us C vs U i j, cs = es ++ (us ++ C::vs) ∧ U ⊆ Ω ∧
    Visits G A i b (us++C::vs) ∧ Greedy.Uses Visit.letter U (us++C::vs) ∧
    Greedy.Full Visit.letter U (C::vs) ∧ (∀ V ∈ vs, V.letter ≠ C.letter) ∧
    p ≤ j ∧ j ≤ q ∧ AllRaised G A (R j) C.last ∧
    Alerts H D t L 0 (x+(moves es).sum) us ∧
    ¬ Alphabet.Ask G A D (x+(moves es).sum) i b (us++C::vs) μ R p j k

end VASS.Ordinary.Raw.Terminal.Redemption
