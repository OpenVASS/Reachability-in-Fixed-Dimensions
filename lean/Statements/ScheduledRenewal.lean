import Statements.TrialAnswers

/-! A uniform bound for all marked trials, including those
begun inside a successful prefix. Only the two finite
alphabets and the number of tests enter the trial count. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.Alphabet Outer.RankSelection Greedy Greedy.Marks

noncomputable def roundSize (d P k : ℕ) :=
  count (k+1) (Fintype.card (GapLabel d P)) (Fintype.card (Kind d P))

noncomputable def allUnits (d P k : ℕ) :=
  roundSize d P k * (roundSize d P k+1) ^ Fintype.card (Kind d P)

def ScheduledRenewal : Prop :=
  ∀ {d P n J N c r e f s g a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x y : Stock d) (B : Thresholds) (U : ℝ)
    (μ R : ℕ → ℕ) (funds : List (Sponsor d P)) (w : List (View d P)),
    let V := silentSpace H A.waiting
    TrialRules G A H Z T B U P n J N c r e f s g μ →
    allUnits d P T.card ≤ N+1 → Fintype.card (Kind d P) ≤ J+1 →
    Region G A V Z T x B U n J Finset.univ funds a b y w → Monotone R →
    PendingChoice G A Z V T funds (w.length*fraction J) y a b (moves (trail w)) c (r-1)
      μ R ((N+1)*trialWidth d P s) ((N+1)*(J+1))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
