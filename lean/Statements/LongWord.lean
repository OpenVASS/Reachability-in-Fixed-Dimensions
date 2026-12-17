import Statements.LightPlan

/-! The critical unshifted case. Only the alphabet, the dimension
and the current rank determine the number of outer tests. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.RankSelection

open Travel Linear Linear.Ordered Linear.Grouping

def Initial : Range := fun j p V T =>
  Supported T V ∧ p+dimension V ≤ 2*j+1

def Critical : Range := fun r p V T =>
  Supported T V ∧ p+dimension V = 2*r ∧ r < p ∧
    2 ≤ dimension V ∧ dimension V+2 ≤ T.card

def LongAt (Q : Range) (r c f g : ℕ) :=
  ∀ {d L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (R : ℕ → ℕ),
    Scene G A H L → Q r (rankOn H A.waiting) (silentSpace H A.waiting) T →
    P ≤ L → a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → cs.length ≤ L+1 →
    Ledger.Paid T x (Retain.moves cs) → Monotone R →
    ∀ p q z, p + Scan.width d (elementary g (d+P) + z) ≤ q →
    ∃ i l, WindowLeft d p q z i l ∧
      let M := selectionCost f 3 1 (L+R i)
      Plan G A T x a b (Retain.moves cs) c (r-1) M M (R l)

def LongWord : Prop := ∃ c f g, ∀ r, 3 ≤ r → LongAt Critical r c f g

end VASS.Ordinary.Raw.Terminal.Outer.RankSelection

namespace VASS.Ordinary

def EvenFromLong : Prop :=
  Raw.Terminal.Outer.RankSelection.LongWord → EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
