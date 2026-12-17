import Statements.ShortStock

/-! Real movements listed at actual positions. An edge advances
the old run, a stop keeps the current control and marking.
The size bound for the stops excludes all old interior stocks. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n k L V h s U B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J D W : Finset (Fin d)} {H : Space d} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {m : Fin n → Stock d}

inductive Dated (G : List (Arc d)) (W : Finset (Fin d)) (L : ℕ) :
    Config d → List (Arc d) → Config d → List (Site d) → Prop
  | nil (x) : Dated G W L x [] x []
  | edge {x y z a w t} : a ∈ G → Arc.Fires a x y → Dated G W L y w z t →
      Dated G W L x (a::w) z t
  | stop {x y w} {Y : Site d} {t} : Y.Ready L → Y.graph ⊆ G → (Y.test = W ∧ Y.guard = W) →
      Y.pc = x.pc → Y.old = marking x → Dated G W L x w y t → Dated G W L x w y (Y::t)

def billSum (t : List (Site d)) := (t.map Site.move).sum

structure Timed (G : List (Arc d)) (D : Finset (Fin d)) (A : Chunk d)
    (L E B : ℕ) (t : List (Site d)) : Prop where
  dated : Dated G A.waiting L A.start A.word A.finish t
  count : t.length ≤ B
  paid : ∀ i ∈ D, ∀ u v, t = u ++ v → -(E : ℝ) ≤ (A.start.stock i : ℝ) + billSum u i
  finish : ∀ i, |(A.start.stock i : ℝ) + billSum t i - A.finish.stock i| ≤ E

def TimedSites : Prop :=
  ∃ b, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d) (D : Finset (Fin d))
    (L s h U : ℕ), d ≤ L → G.length ≤ L → BoundUpdates G L → CoversClosed G H →
    A.Good G s h U → Compressible (silentSpace H A.waiting) D →
    ∃ t, Timed G D A L (elementary b (L+U)) (4*d+2) t

end VASS.Ordinary.Raw.Terminal
