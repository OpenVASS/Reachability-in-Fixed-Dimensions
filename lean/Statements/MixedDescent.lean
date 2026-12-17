import Statements.MixedRound
import Statements.MixedLift
import Statements.MixedEdit

/-! Descent for a chain in six counters. A state always projects
to the input chain at arbitrary ports. Only the bound on the current
description changes. The reserve uses the fixed entry data. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget

noncomputable section

variable {d : ℕ}

def Job.pending (L : ℕ) (j : Job d) : Pending d :=
  ⟨j.tier,fun b => j.active \ (if b then j.outlet L else j.inlet L)⟩

def fee (e : Entry) (L : ℕ) (j : Job d) :=
  Pending.amount (quota d e.cap) (j.pending L)

def State (s : Chain d) (e : Entry) (b L w : ℕ) :=
  e.Fits L ∧ ∃ t : Tree d (Job d),
    Tree.Lift Job.visit (fun j => j.Valid e b L) L s t ∧
    (t.body Job.visit).size ≤ L ∧ t.weight (fee e L) = w

def ChangeStep : Prop :=
  ∀ b, ∃ c, ∀ {d : ℕ} (s : Chain d) (e : Entry) (n L w : ℕ),
    d = 6 → d ≤ n → s.Problem e.initial → w ≤ n → State s e b L w →
    ∃ Y ≤ (elementary c)^[elementary c n + 1] (n+L),
      s.Closed Y ∨ ∃ v < w, State s e b Y v

end
end VASS.Ordinary.Raw.Terminal.Mixed
