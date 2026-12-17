import Statements.RequestStock

/-! WA §6.3, splitting into ranges and individual exceptions.
At most two threshold crossings per test suffice. Each range
uses its actual entrance mass as the lower reference. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

def MassCap (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (β : ℝ) :=
  ∀ us, us <+: cs → mass T (x+(moves us).sum) ≤ β

def Future (J : Finset (Fin d)) (x : Stock d) (ds : List (Visit d P)) (α : ℝ) :=
  ∀ i ∈ J, ∃ vs, vs <+: ds ∧ α < (x+(moves vs).sum) i

/-- One range cs and the rest ds of the word, including all exceptions
and ranges still to come. A rapid rise gives a fixed set R of small rows
and a much larger stock on every other row at some later boundary. -/
def Range (T : Finset (Fin d)) (L : ℕ) (x : Stock d) (cs ds : List (Visit d P)) :=
  ∃ β, MassCap T x cs β ∧
    (β ≤ L * mass T x ∨ ∃ R ⊆ T, Ceiling R x cs (mass T x) ∧
      Future (T \ R) (x+(moves cs).sum) ds (L*β))

inductive Ranges (T : Finset (Fin d)) (L : ℕ) : Stock d → List (Visit d P) → ℕ → Prop
  | last {x cs} : Range T L x cs [] → Ranges T L x cs 0
  | cons {x cs C ds n} : Range T L x cs (C::ds) →
      Ranges T L (x+(moves cs).sum+C.moves.sum) ds n →
      Ranges T L x (cs++C::ds) (n+1)

def RangeStock : Prop :=
  ∀ {d P : ℕ} (T : Finset (Fin d)) (L : ℕ) (x : Stock d) (cs : List (Visit d P)),
    1 ≤ L → Ledger.Paid T x (moves cs) →
    ∃ n ≤ 2*T.card, Ranges T L x cs n

end Retain
end VASS.Ordinary.Raw.Terminal
