import Statements.InitialRegion

/-! Settlement against the last complete section of the refined
word. A successful test provides one site per original donor.
The prefix may be empty. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.Alphabet Outer.RankSelection Greedy

variable {d P : ℕ}

structure FirstRules (G : List (Arc d)) (A : Chunk d) (H : Space d) (Z : Reservation d)
    (T : Finset (Fin d)) (B : Thresholds) (U β : ℝ) (P L J N c r e f s g t : ℕ)
    (μ : ℕ → ℕ) : Prop where
  trial : TrialRules G A H Z T B U P (L+1) J N c r e f s g μ
  initial : InitialRegionAt t
  scene : Scene G A H L
  width : P ≤ L
  rank : 2 ≤ rankOn (silentSpace H A.waiting) T
  units : allUnits d P T.card ≤ N+1
  kinds : Fintype.card (Kind d P) ≤ J+1
  sizes : (L+1)*(L+1) ≤ J
  bands : ∃ C W, B.Valid d C W U β ∧ (L+1)*(2*W+1) ≤ J

def donorTests (d P s N : ℕ) := (N+1)*trialWidth d P s

def donorSites (J N L : ℕ) := (N+1)*(J+1)+(L+1)

def DonorRenewal : Prop :=
  ∀ {d P L J N c r e f s g t a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (B : Thresholds) (U β : ℝ)
    (μ R : ℕ → ℕ) (cs ds : List (Visit d P)) (F : Visit d P),
    let V := silentSpace H A.waiting
    let ws := cs++F::ds
    FirstRules G A H Z T B U β P L J N c r e f s g t μ →
    Visits G A a (b+1) ws → PoolsAt G A ws → Subcones Z.cone ws → ws.length ≤ L+1 →
    Z.Ready G A V T x a b (moves ws) J → Paid T x (moves ws) →
    RankFloor V T x (moves ws) β →
    mass T x + (selectionCost t 3 1 L : ℝ) * travel T (moves ws) ≤ U →
    (∀ E ∈ cs, ∃ Y ∈ F::ds, Qualifies V x E Y) →
    Monotone R → (∀ i, AllRaised G A (R i) F.last) →
    Z.Choice G A V T x a b (moves ws) c (r-1) μ R (donorTests d P s N) (donorSites J N L)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
