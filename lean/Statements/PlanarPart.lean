import Statements.ContactBands
import Statements.ProjectedPart

/-! A selected list at actual positions on a peak part. The test on
a row may be dropped from the access trip only after that row has
hit T. All selected changes restore the full waiting set. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n L E X T M U B l p r b c N K s h : ℕ} {G w u v : List (Arc d)}
    {W F D : Finset (Fin d)} {x y z : Config d} {A : Chunk d}
    {H : Space d} {t us vs : List (Site d)} {Y : Site d} {i : Fin d}
    {m : Fin n → Stock d} {a : Fin n → ℝ} {α : Stock d}

structure SiteAt (G : List (Arc d)) (A : Chunk d) (M T : ℕ)
    (k : Fin A.word.length) (Y : Site d) : Prop where
  ready : Y.Ready M
  graph : Y.graph ⊆ G
  test : Y.test = A.waiting
  cut : ∃ z, Run G A.start (A.word.take (k.val+1)) z ∧ Y.pc = z.pc ∧ Y.old = marking z
  hit : ∀ i ∈ A.waiting \ Y.guard, Reaches (marking A.start) (A.word.take (k.val+1)) i T

inductive AtCuts (G : List (Arc d)) (A : Chunk d) (M T : ℕ) :
    ℕ → ℕ → List (Site d) → Prop
  | nil {l r} : l ≤ r → AtCuts G A M T l r []
  | cons {l r} {k : Fin A.word.length} {Y t} :
      l ≤ k.val → k.val < r → SiteAt G A M T k Y → AtCuts G A M T (k.val+1) r t →
      AtCuts G A M T l r (Y::t)

structure PeakPlan (G : List (Arc d)) (D : Finset (Fin d)) (A : Chunk d)
    (M T E : ℕ) (t : List (Site d)) : Prop where
  dates : AtCuts G A M T 0 A.word.length t
  count : t.length ≤ M
  paid : ∀ i ∈ D, ∀ r s, t = r ++ s → -(E : ℝ) ≤ (A.start.stock i : ℝ) + billSum r i
  finish : ∀ i, |(A.start.stock i : ℝ) + billSum t i - A.finish.stock i| ≤ E

def PlanarPart : Prop :=
  ∃ a b, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (A : Chunk d)
    (D : Finset (Fin d)) (L s h U : ℕ) (R : ℕ → ℕ) (p q z : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → CoversClosed G H → A.Good G s h U →
    dimension (silentSpace H A.waiting) ≤ 2 → Monotone R →
    p + Scan.width d (StockPath.contactCost d + z) ≤ q →
    ∃ x y, WindowLeft d p q z x y ∧
      ∃ t, PeakPlan G D A (elementary a (L+R x)) (R y) (elementary b (L+U)) t

end VASS.Ordinary.Raw.Terminal
