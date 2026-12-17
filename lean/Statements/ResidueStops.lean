import Statements.MovementPlan
import Statements.ScannedPanel

/-! Lift the comparison to residue controls. Each simultaneous
position gets a distinct name and the check at the old marking,
clipped at the permitted check size. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}

structure CheckList (d : ℕ) where
  graph : List (Arc d)
  project : ℕ → ℕ
  start : ℕ
  finish : ℕ
  script : List (Event d)
  site : Check d → Site d

structure CheckList.Printed (C : CheckList d) (G : List (Arc d)) (x : Config d)
    (w : List (Arc d)) (y : Config d) (t : List (Site d)) (D S : ℕ) : Prop where
  start : C.project C.start = x.pc
  finish : C.project C.finish = y.pc
  size : C.graph.length = G.length * D^d
  project : ∀ a ∈ C.graph, projectArc C.project a ∈ G
  route : Script C.graph C.start C.script C.finish
  word : (bare C.script).map (projectArc C.project) = w
  residue : ∀ v, Walk C.graph C.start v C.finish →
    ∀ i, (D : ℤ) ∣ effect v i - effect (bare C.script) i
  sites : (marks C.script).map C.site = t
  distinct : ((marks C.script).map Check.name).Nodup
  control : ∀ j ∈ marks C.script, (C.site j).pc = C.project j.pc
  checks : ∀ j ∈ marks C.script, ∀ i, j.amount i = min ((C.site j).old i).toNat (allowance S)

structure CheckList.Exact (C : CheckList d) (G : List (Arc d)) (x : Config d)
    (w : List (Arc d)) (y : Config d) (t : List (Site d)) (D S : ℕ) : Prop
    extends C.Printed G x w y t D S where
  old : ∀ u j v, C.script = u ++ .stop j :: v → ∀ i,
    (C.site j).old i = marking x i + effect (bare u) i

def ResidueStops : Prop :=
  ∀ {d : ℕ} (G : List (Arc d)) (W : Finset (Fin d)) (L S D : ℕ)
    (x y : Config d) (w : List (Arc d)) (t : List (Site d)),
    0 < D → Dated G W L x w y t → ∃ C, CheckList.Exact C G x w y t D S

end VASS.Ordinary.Raw.Terminal
