import Statements.GapBands

/-! At a repeated cut the offers can be replaced by their sum.
Fill unused cuts with zero, so that arbitrary divisions of the
list now give disjoint visits with the usual inclusive endpoints. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P : ℕ}

inductive AtCuts (G : List (Arc d)) (A : Chunk d) :
    ℕ → ℕ → List (Stock d) → Prop
  | nil (a) : AtCuts G A a a []
  | cons {a b x p} : OfferedAt G A a x → AtCuts G A (a+1) b p → AtCuts G A a b (x::p)

def RegularCuts (G : List (Arc d)) (A : Chunk d) (F : Visit d P) :=
  AtCuts G A F.first (F.last+1) F.moves

def CutOffers : Prop :=
  ∀ {d P a b : ℕ} (G : List (Arc d)) (A : Chunk d) (cs : List (Visit d P)),
    Run G A.start A.word A.finish → Visits G A a b cs → PoolsAt G A cs →
    ∃ ds, Visits G A a b ds ∧ PoolsAt G A ds ∧ Aligned cs ds ∧
      (∀ F ∈ ds, RegularCuts G A F) ∧ Coarsens (moves cs) (moves ds) ∧
      List.Forall₂ (fun F E => Budget F.letter F.moves E.moves) cs ds

def CutDivide : Prop :=
  ∀ {d P a b : ℕ} (G : List (Arc d)) (A : Chunk d) (F : Visit d P)
    (p q : List (Stock d)),
    F.Valid G A → PoolAt G A F → F.first ≤ a → b ≤ F.last+1 →
    AtCuts G A a b (p++q) → p ≠ [] →
    ∃ E : Visit d P, E.Valid G A ∧ PoolAt G A E ∧ RegularCuts G A E ∧ E.letter = F.letter ∧
      E.first = a ∧ E.moves = p ∧ AtCuts G A (E.last+1) b q

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
