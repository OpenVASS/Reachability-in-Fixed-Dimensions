import Statements.GapTop

/-! A purely local membership test at a gap. The replacement word
is existential and has no supplied length bound. -/

namespace VASS.Ordinary.Raw.Chain

variable {d : ℕ}

structure Model.Local (A : Model d) (x y : Stocking d) (P R : ℕ) : Prop where
  cols : Fintype.card A.X ≤ 5*P
  rows : Fintype.card A.R + d ≤ 5*P
  coeff : Linear.Fits (2^P) A.row
  rhs : Linear.SmallReadings (2^(R+P)) A.row A.old
  start : A.input A.old = x
  finish : A.output A.old = y

def Model.Realizes (A : Model d) (J : Journey d) (P R : ℕ) :=
  A.Local J.start.stock J.finish.stock P R ∧
    ∀ v, A.Same v → Linear.Bounded (portLimit R) v →
      ∃ w, Run J.graph (Journey.atStock J.start (A.input v)) w (Journey.atStock J.finish (A.output v))

def HasPorts (J : Journey d) (D : ℕ) :=
  ∃ g : Finset ℕ, g.card ≤ D ∧ ∀ B R, 2 ≤ B → D ≤ B → B^D ≤ R →
    Avoids g B R → ∃ A : Model d, A.Realizes J (B^D) R

def PortTest (k : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Ready L (.visit J) → cycleRank J.graph ≤ k →
    HasPorts J (elementary c L)

def ExactTest (k : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Ready L (.visit J) → cycleRank J.graph = k →
    HasPorts J (elementary c L)

def PortLength : Prop :=
  ∀ k, GapPorts k → (PortTest (k+1) ↔ GapPorts (k+1))

end VASS.Ordinary.Raw.Chain
