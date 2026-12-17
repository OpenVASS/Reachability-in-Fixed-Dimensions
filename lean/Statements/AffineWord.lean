import Statements.AffineReply
import Statements.RankSelection
import Statements.VisitSlices

/-! The unshifted whole-word problem. It suffices to test an
alphabet of entering size or to have few visits. The site plan
may depend on the full current graph. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.RankSelection

open Travel Linear Linear.Ordered Linear.Grouping

/-- The index, waiting rank, silent space and current tests determine
whether an instance may be passed to a lower selection rule. -/
abbrev Range := ∀ {d : ℕ}, ℕ → ℕ → Space d → Finset (Fin d) → Prop

def AfterOne : Range := fun r p V T =>
  Supported T V ∧ p+dimension V ≤ 2*r

def WordAt (Q : Range) (r c f g : ℕ) :=
  ∀ {d L a b P n k : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
      (T : Finset (Fin d)) (x : Stock d) (m : List (Stock d)) (R : ℕ → ℕ),
    Scene G A H L → Q r (rankOn H A.waiting) (silentSpace H A.waiting) T →
    d ≤ n → P ≤ L → k ≤ L+1 → (P ≤ n ∨ k ≤ n) →
    Pooled G A a b P k → OfferedList G A a b m → Ledger.Paid T x m → Monotone R →
    ∀ p q z, p + Scan.width d (elementary g n + z) ≤ q →
    ∃ i l, WindowLeft d p q z i l ∧
      let M := selectionCost f 3 1 (L+R i)
      Plan G A T x a b m c (r-1) M M (R l)

def WordRule (c f g : ℕ) := ∀ r, 4 ≤ r → WordAt AfterOne r c f g

def AffineWord : Prop := ∃ c f g, WordRule c f g

end VASS.Ordinary.Raw.Terminal.Outer.RankSelection

namespace VASS.Ordinary

def EvenFromWord : Prop :=
  Raw.Terminal.Outer.RankSelection.AffineWord → EvenBound ∧ SearchBound evenCase floorIndex

end VASS.Ordinary
