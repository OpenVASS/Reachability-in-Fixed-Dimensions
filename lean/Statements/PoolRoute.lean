import Statements.StoredPools
import Statements.MovementPlan

/-! One portion of a peak part. W is still waiting, F consists of
the coordinates that must be kept exactly in this portion. The
cost of a site and the number of sites are independent of U. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B E M U N : ℕ} {G H w u v : List (Arc d)}
    {W F : Finset (Fin d)} {J : Journey d} {x y z : Config d} {i : Fin d}
    {f : ℕ → ℕ} {a : Arc d} {t s : List (Site d)} {Y : Site d}

inductive Placement (G : List (Arc d)) (W F : Finset (Fin d)) (L : ℕ) :
    Config d → List (Arc d) → Config d → List (Site d) → Prop
  | nil (x) : Placement G W F L x [] x []
  | edge {x y z a w t} : a ∈ G → Arc.Fires a x y → Placement G W F L y w z t →
      Placement G W F L x (a::w) z t
  | stop {x y w} {Y : Site d} {t} : Y.Ready L → Y.graph ⊆ G → Y.test = W → Y.guard = F →
      Y.pc = x.pc → Y.old = marking x → Placement G W F L x w y t →
      Placement G W F L x w y (Y::t)

/-- Every cut in the list of movements is paid for by a prefix of the old run. -/
structure Matched (w : List (Arc d)) (E : ℕ) (t : List (Site d)) : Prop where
  close : ∀ i, |(effect w i : ℝ) - billSum t i| ≤ E
  cuts : ∀ a b, t = a ++ b → ∃ u v, w = u ++ v ∧
    ∀ i, |(effect u i : ℝ) - billSum a i| ≤ E

def routeCap (d L B : ℕ) :=
  let D := storedSize d L B
  L + (D+1) + visitCap d D L

def routeError (d L B U : ℕ) :=
  let D := storedSize d L B
  (D+1) * (residual d D L U * L + L)

def PoolRoute : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (W F : Finset (Fin d)) (x y : Config d)
    (w : List (Arc d)) (L B U : ℕ), G.length ≤ L → BoundUpdates G L →
    Run G x w y → F ⊆ W → Below F (marking x) w B → Below W (marking x) w U →
    ∃ t, Placement G W F (routeCap d L B) x w y t ∧ t.length ≤ storedSize d L B + 1 ∧
      Matched w (routeError d L B U) t

end VASS.Ordinary.Raw.Terminal
