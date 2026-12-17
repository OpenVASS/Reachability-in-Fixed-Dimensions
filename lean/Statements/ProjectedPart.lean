import Statements.PoolRoute
import Statements.ReleaseAccess

/-! A peak part carries its list of placements on the old run
and cuts at which extra circuits can later be inserted. Neither
the period nor the height of a new peak enters the choice. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d B E L M U N p q s h : ℕ} {G w u v : List (Arc d)}
  {W F K D : Finset (Fin d)} {A : Chunk d} {x y z : Config d}
  {t r : List (Site d)} {Y : Site d} {a : Arc d} {H : Space d}
  {P : Portion d} {ps : List (Portion d)} {b : Row d}

inductive Placed (G : List (Arc d)) (W : Finset (Fin d)) (M : ℕ) :
    List (Portion d) → List (Site d) → Prop
  | nil : Placed G W M [] []
  | cons {P : Portion d} {x y : Config d} {ps t r} :
      x.pc = P.start → y.pc = P.finish → marking x = P.old →
      Placement G W P.guard M x P.word y t →
      Placed G W M ps r → Placed G W M (P::ps) (t++r)

def Staged (G : List (Arc d)) (A : Chunk d) (M : ℕ) (t : List (Site d)) :=
  ∃ B K ps, Portions G B A.start.pc A.finish.pc (marking A.start) A.word A.waiting K ps ∧
    Placed G A.waiting M ps t

structure Selected (G : List (Arc d)) (D : Finset (Fin d)) (A : Chunk d)
    (M E : ℕ) (t : List (Site d)) : Prop where
  access : Staged G A M t
  count : t.length ≤ M
  paid : ∀ i ∈ D, ∀ r s, t = r ++ s → -(E : ℝ) ≤ (A.start.stock i : ℝ) + billSum r i
  finish : ∀ i, |(A.start.stock i : ℝ) + billSum t i - A.finish.stock i| ≤ E

def ProjectedPart : Prop :=
  ∃ a b, ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L s h U : ℕ),
    d ≤ L → G.length ≤ L → BoundUpdates G L → A.Good G s h U →
    rankOn (cycleSpace G) A.waiting ≤ 2 →
    ∃ t, Selected G Finset.univ A (elementary a (L+s)) (elementary b (L+s+U)) t

end VASS.Ordinary.Raw.Terminal
