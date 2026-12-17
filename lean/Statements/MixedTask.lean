import Statements.ScanBatch
import Statements.LastInterval
import Statements.FiveInterval

/-! The three kinds of distinguished visits in the six-counter
argument. The initial, local and current bounds have different uses.
At rank five the local bound never changes. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget Linear Linear.Ordered Linear.Grouping

noncomputable section

structure Entry where
  initial : ℕ
  test : ℕ
  cap : ℕ

def Entry.Fits (e : Entry) (L : ℕ) :=
  e.initial ≤ e.cap ∧ e.test ≤ e.cap ∧ Head.entry e.initial ≤ e.cap ∧ e.cap ≤ L

structure Job (d : ℕ) where
  visit : Journey d
  space : Space d
  tier : Tier

namespace Job

variable {d : ℕ} (j : Job d)

def Valid (e : Entry) (b L : ℕ) :=
  match j.tier with
  | .original => Original j.visit e.initial e.test b
  | .framed => Used j.visit L ∧ cycleSpace j.visit.graph ≤ j.space ∧
      dimension j.space = 5 ∧ LocalBound j.visit e.cap ∧
      (j.visit.graph.length ≤ e.cap ∨ Framed j.visit j.space L ∧ Positive j.space)
  | .last => Used j.visit L ∧ cycleSpace j.visit.graph ≤ j.space ∧ dimension j.space = 4

def active : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun i => ∃ x ∈ j.space, x i ≠ 0

def inlet (L : ℕ) := j.active.filter fun i => j.visit.start.stock i ≤ L
def outlet (L : ℕ) := j.active.filter fun i => j.visit.finish.stock i ≤ L

def task (e : Entry) (L : ℕ) : ScanTask d :=
  ⟨j.visit,j.space,j.active,j.inlet L,j.outlet L,
    if j.tier = .framed then e.cap else L⟩

def Event (e : Entry) (L N : ℕ) :=
  (j.tier ≠ .original ∧ Low j.visit j.active (j.inlet L) (j.outlet L) N) ∨
  (j.tier = .original ∧ Head.Into j.visit e.initial N) ∨
  (j.tier = .framed ∧ Trim j.visit e.cap N) ∨
  (j.tier = .last ∧ Lower j.visit N)

end Job

def TaskStep : Prop :=
  ∃ c, ∀ {d b L U : ℕ} (j : Job d) (e : Entry),
    d ≤ L → e.Fits L → j.Valid e b L → j.tier ≠ .original →
    ((j.task e L).Drop U → j.Event e L (elementary c (L+U))) ∧
    ∀ X Y M E s K, (j.task e L).Full L X Y U M E → M ≤ s → K ≤ Y →
      j.Event e L (elementary c (L+U+K+E)) ∨ Provides j.visit M s K

end
end VASS.Ordinary.Raw.Terminal.Mixed
