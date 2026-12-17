import Statements.MixedPair
import Statements.MixedRank
import Statements.ScanPrice
import Statements.Carry

/-! Two adjacent ranks above a joint lower call. In an internal
call, the original labels belong to the caller. A framed job there
always comes from an ordinary input graph. At the top, full rank
can also create a longer framed job. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Linear

noncomputable section

variable {d : ℕ}

def Good (top : Bool) (r b : ℕ) (P : Journey d → Prop) (e : Entry) (X : ℕ) (j : Job d) :=
  Valid r b P e X j ∧ (top = false →
    (j.tier = .original → P j.visit) ∧ (j.tier = .framed → j.visit.graph.length ≤ e.cap))

def Live (top : Bool) (r b t L : ℕ) (P : Journey d → Prop) (s : Chain d)
    (e : Entry) (X w : ℕ) :=
  L ≤ X ∧ t ≤ X ∧ e.Fits X ∧ ∃ u : Tree d (Job d),
    Tree.LiftAt Job.visit (Good top r b P e X) r X s u ∧
    (u.body Job.visit).size ≤ X ∧ u.weight (fee e X) = w

def Answer (P : Journey d → Prop) (s : Chain d) (L K : ℕ) :=
  ∃ M Y, L ≤ M ∧ M ≤ Y ∧ Y ≤ K ∧
    ((∀ Z, P Z → Provides Z M Y K) → s.Closed K)

/-- Only the nonoriginal jobs participate in simultaneous scans.
A bounded reading at an exterior mark can end the scan immediately. -/
def Paced (top : Bool) (r j a : ℕ) :=
  ∀ {I : Type} [Fintype I] {d b X n : ℕ} (P : Journey d → Prop) (e : Entry) (J : I → Job d),
    (top = true → d = r+2) → d ≤ X → d ≤ n → e.Fits X → e.cap ≤ n →
    Fintype.card I ≤ n → (∀ i, (J i).tier ≠ .original) →
    (∀ i, Good top r b P e X (J i)) →
    (∃ i, Low (J i).visit (J i).active ((J i).inlet X) ((J i).outlet X) (scanPrice a j n X)) ∨
    ScanResult (fun i => (J i).task e X) j X (scanPrice a j n X)

/-- The same threshold t can be used at consecutive levels. -/
def Lower (r j t : ℕ) := Carry r (fun X => twoCalls j (max X t))

end
end VASS.Ordinary.Raw.Terminal.Mixed.Pair
