import Statements.Components

/-! A single-store group after decomposition into component visits.
The small projected graphs have the new levels and the actual
traversals. Port stocks can vary in the two-way simulation. -/

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping

variable {d : ℕ}

def projectVisit (Q : ℕ) (J : Journey d) : Journey d :=
  ⟨J.graph.map (Store.project Q), J.word.map (Store.project Q),
    projectConfig Q J.start, projectConfig Q J.finish⟩

def atStock (x : Config d) (b : Fin d → ℕ) : Config d := ⟨x.pc,b⟩

structure Projected (J : Journey d) (G : List (Arc d)) (Q : ℕ)
    (K : Space d) (E : ℕ) : Prop where
  embedded : Embedded G Q J
  strong : (projectVisit Q J).instanceOf.stronglyConnected
  run : Run (projectVisit Q J).graph (projectVisit Q J).start
    (projectVisit Q J).word (projectVisit Q J).finish
  levels : ∃ r, Levels (projectVisit Q J).graph K r E ∧
    liftMark J.start.stock - r (Store.control Q J.start.pc) ∈ K ∧
    liftMark J.finish.stock - r (Store.control Q J.finish.pc) ∈ K
  exact : ∀ a b v,
    Run (projectVisit Q J).graph (atStock (projectVisit Q J).start a)
      v (atStock (projectVisit Q J).finish b) ↔
    ∃ u, Run J.graph (atStock J.start a) u (atStock J.finish b) ∧
      u.map (Store.project Q) = v

def InstalledComponents : Prop :=
  ∀ {d : ℕ} (W : Journey d) (H : Space d) (r : Representatives d) (f : Row d)
    (Q E : ℕ) (T : Stock d → ℤ → Stock d),
    W.Installed H r f Q E T →
    ∃ u js bs, u.map (Store.project Q) = W.word ∧
      ComponentRoute (Store.product W.graph f Q) (Store.liftConfig f Q W.start) u
        (Store.liftConfig f Q W.finish) js bs ∧
      js.length ≤ W.graph.length * Store.width Q + 1 ∧
      (∀ J ∈ js, J.Projected W.graph Q (wall H f) E) ∧
      ∀ a ∈ bs, Store.project Q a ∈ W.graph ∧
        Store.value Q a.dst = Store.value Q a.src + pairing f a.change

end VASS.Ordinary.Journey
