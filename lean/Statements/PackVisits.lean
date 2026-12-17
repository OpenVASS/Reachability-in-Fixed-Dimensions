import Statements.VisitDivision

/-! In a supporting interval we may group adjacent fragments
of the same letter back into visits. Control the cost by the
number of original visits, independently of the variation cutoff. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P : ℕ}

structure VisitPack (G : List (Arc d)) (A : Chunk d) (a b : ℕ)
    (cs ds : List (Visit d P)) : Prop where
  visits : Visits G A a b ds
  pools : PoolsAt G A ds
  word : moves ds = moves cs
  cuts : ∀ us, us <+: ds → ∃ vs, vs <+: cs ∧ moves us = moves vs
  old : ∀ E ∈ ds, ∃ F ∈ cs, F.letter = E.letter
  cover : ∀ F ∈ cs, ∃ E ∈ ds, E.letter = F.letter

def PackVisits : Prop :=
  ∀ {d P a b n : ℕ} (G : List (Arc d)) (A : Chunk d) (cs : List (Visit d P)),
    Visits G A a b cs → PoolsAt G A cs → LetterBlocks n cs →
    ∃ ds, VisitPack G A a b cs ds ∧ ds.length ≤ n

def PackSections : Prop :=
  ∀ {d P a b n k : ℕ} (G : List (Arc d)) (A : Chunk d) (cs : List (Visit d P))
    (Ω : Finset (Letter d P)),
    Visits G A a b cs → PoolsAt G A cs → LetterBlocks n cs →
    Greedy.Complete Visit.letter Ω k cs →
    ∃ ds, VisitPack G A a b cs ds ∧ ds.length ≤ k*n ∧ Greedy.Complete Visit.letter Ω k ds

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
