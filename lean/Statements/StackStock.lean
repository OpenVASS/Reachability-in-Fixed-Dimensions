import Statements.ProjectedStack
import Statements.ProjectionRanks

/-! The real assignment on one peak part. The assignment has
one simultaneous position at each closing cut. All its stocks
are tested with one common additive error. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V U M p q n : ℕ} {G w u v r c t : List (Arc d)} {x y z : Config d}
  {W : Finset (Fin d)} {A : Chunk d} {a : Arc d} {cs : List (List (Arc d))}

variable {H : Space d} {m : Fin n → Stock d} {J D : Finset (Fin d)}
  {α : Stock d} {E : ℕ}

def beforeSum (m : Fin n → Stock d) (b : ℕ) : Stock d :=
  ∑ k, if k.val < b then m k else 0

def Keeps (D : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d) :=
  ∀ i ∈ D, ∀ b, 0 ≤ α i + beforeSum m b i

structure StackStock (G : List (Arc d)) (H : Space d) (A : Chunk d)
    (m : Fin A.word.length → Stock d) (E : ℕ) : Prop where
  options : ∀ k, ∃ y w, Run G A.start (A.word.take (k.val+1)) y ∧
    Return G A.waiting A.waiting (marking y) y.pc w ∧ liftRow (effect w) = m k
  silent : ∀ k, m k ∈ silentSpace H A.waiting
  error : ∀ b i, |beforeSum m b i - (effect (A.word.take b) i : ℝ)| ≤ E
  total : ∀ i, |(A.start.stock i : ℝ) + (∑ k, m k) i - A.finish.stock i| ≤ E
  paid : ∀ D (α : Stock d), (∀ i ∈ D, (A.start.stock i : ℝ) ≤ α i) →
    Keeps D (fun i => α i + E) m

def FreshStock : Prop :=
  ∃ a, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (s h U L : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → CoversClosed G H → A.Good G s h U →
    ∃ m, StackStock G H A m (elementary a (L+U))

end VASS.Ordinary.Raw.Terminal
