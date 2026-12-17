import Statements.StockLedger
import Statements.VisitWord
import Statements.ThinStore

/-! The case of WA §6.3 with no stock tests, also applicable when
each tested account covers its own total debits at entry. The
number of tests depends only on the alphabet, while the length
and access costs may depend on the full graph. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : ℕ} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

variable {C D' : Visit d L} {cs ds us vs : List (Visit d L)}
    {js : List (Journey d)} {bs : List (Arc d)}
variable {R μ : ℕ → ℕ} {Ω Ω' : Finset (Letter d L)}

/-- A common estimate for success at an individual visit and for
the simultaneous replacement allowed after any failed test. -/
structure VisitTest (G : List (Arc d)) (A : Chunk d) (P : ℕ) (μ : ℕ → ℕ) : Prop where
  increasing : Monotone μ
  cap : ∀ B, P + visitCap d P P ≤ μ B
  positive : ∀ B, 1 ≤ μ B
  failed : ∀ B k, k ≤ A.word.length → ¬ AllRaised G A B k →
    ∀ a b T, a ≤ b → b ≤ k → ∀ m, OfferedList G A a b m →
      ∃ t, AtPeaks G A (μ B) T a b t ∧ t.length ≤ μ B ∧ Coarsens m (t.map Site.move)

def FreeSelection : Prop :=
  ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (L P s r : ℕ)
    (R : ℕ → ℕ) (p q z : ℕ) (m : List (Stock d)),
    d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G P →
    (∀ J, Slot G J → J.graph.length ≤ P) → cycleSpace G ≤ H →
    Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) →
    Responsive A.waiting H → rankOn H A.waiting ≤ r+1 → 2 ≤ r →
    Monotone R → p + Scan.width d (Fintype.card (Letter d P) + z) ≤ q →
    OfferedList G A 0 A.word.length m →
    ∃ x y, WindowLeft d p q z x y ∧
      let M := selectionCost c r 1 (L+s+R x)
      ∃ t, AtPeaks G A M (R y) 0 A.word.length t ∧ t.length ≤ M ∧
        Ledger.Preserves m (t.map Site.move) ∧
        ∀ W α, Ledger.FreeOrder W α m → Ledger.Paid W α (t.map Site.move)

end VASS.Ordinary.Raw.Terminal
