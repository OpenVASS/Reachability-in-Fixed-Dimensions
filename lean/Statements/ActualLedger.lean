import Statements.PaidScan
import Statements.FreeSelection

/-! The actual comparison contributes one private position per closing cut.
Every prefix is tested at the same additive error. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

def opening (C : Chunk d) (E : ℕ) : Stock d := fun i => (C.start.stock i : ℝ) + E

structure ActualLedger (G : List (Arc d)) (H : Space d) (C : Chunk d)
    (E : ℕ) (m : List (Stock d)) : Prop where
  source : OfferedList G C 0 C.word.length m
  integral : ∀ z ∈ m, ∃ v : Row d, liftRow v = z
  silent : ∀ z ∈ m, z ∈ silentSpace H C.waiting
  track : ∀ b i, |(m.take b).sum i - (effect (C.word.take b) i : ℝ)| ≤ E
  finish : ∀ i, |(C.start.stock i : ℝ) + m.sum i - C.finish.stock i| ≤ E
  paid : ∀ D, Ledger.Paid D (opening C E) m

def Payment (G : List (Arc d)) (J : Finset (Fin d)) (C : Chunk d)
    (E M T : ℕ) (m : List (Stock d)) :=
  ∃ t, AtPeaks G C M T 0 C.word.length t ∧ t.length ≤ M ∧
    (t.map Site.move).sum = m.sum ∧ Ledger.Paid (J \ C.waiting) (opening C E) (t.map Site.move)

end VASS.Ordinary.Raw.Terminal.Outer
