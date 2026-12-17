import Statements.TimedSites

/-! Combining the stock estimates across a side. The initial
reading on a newly opened counter is reset to zero. The old
activation stock is charged once against the common ceiling. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n k L V h s U B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J D W : Finset (Fin d)} {H : Space d} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {m : Fin n → Stock d}
  {cs : List (Chunk d)} {α : Stock d} {N : ℕ}

structure MovementPlan (d : ℕ) where
  part : Chunk d
  sites : List (Site d)

namespace MovementPlan

def following (Z : MovementPlan d) (α : Stock d) (i : Fin d) : ℝ :=
  if i ∈ Z.part.opened then 0 else α i + billSum Z.sites i

def Tests (J : Finset (Fin d)) (E : ℕ) : Stock d → List (MovementPlan d) → Prop
  | _, [] => True
  | α, Z::t => (∀ i ∈ J \ Z.part.waiting, ∀ u v, Z.sites = u ++ v →
      -(E : ℝ) ≤ α i + billSum u i) ∧ Tests J E (Z.following α) t

def Costs (G : List (Arc d)) (J : Finset (Fin d)) (L E B : ℕ) (Z : MovementPlan d) :=
  Timed G (J \ Z.part.waiting) Z.part L E B Z.sites

end MovementPlan

structure SideStock (G : List (Arc d)) (J : Finset (Fin d)) (x y : Config d)
    (cs : List (Chunk d)) (L B N : ℕ) (m : List (MovementPlan d)) : Prop where
  parts : m.map MovementPlan.part = cs
  dated : ∀ Z ∈ m, Dated G Z.part.waiting L Z.part.start Z.part.word Z.part.finish Z.sites
  count : (m.flatMap MovementPlan.sites).length ≤ d*B
  ready : ∀ Y ∈ m.flatMap MovementPlan.sites, Y.Ready L
  tests : MovementPlan.Tests J N (liftMark x.stock) m
  finish : ∀ i, |(x.stock i : ℝ) + billSum (m.flatMap MovementPlan.sites) i - y.stock i| ≤ N

def SideStockRule : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (J W : Finset (Fin d))
    (x y : Config d) (w : List (Arc d)) (cs : List (Chunk d)) (s h U L E B : ℕ),
    Sweep G s h U W x w y cs →
    (∀ C ∈ cs, ∃ t, Timed G (J \ C.waiting) C L E B t) →
    ∃ m, SideStock G J x y cs L B (d*(U+E)) m

def LineSide : Prop :=
  ∃ b, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J W : Finset (Fin d))
    (x y : Config d) (w : List (Arc d)) (cs : List (Chunk d)) (L s h U : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → CoversClosed G H →
    Sweep G s h U W x w y cs →
    (∀ C ∈ cs, Compressible (silentSpace H C.waiting) (J \ C.waiting)) →
    ∃ m, SideStock G J x y cs L (4*d+2) (d*(U + elementary b (L+U))) m

end VASS.Ordinary.Raw.Terminal
