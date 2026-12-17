import Statements.MarkedSupport

/-! Local responses for RR §4. Count one unit of resource for
a bisection and the ordinary call it authorizes. A trial has
two different continuations, each using the remaining units. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.Alphabet Outer.RankSelection Greedy Greedy.Marks

variable {d P : ℕ}

structure TrialRules (G : List (Arc d)) (A : Chunk d) (H : Space d) (Z : Reservation d)
    (T : Finset (Fin d)) (B : Thresholds) (U : ℝ) (P n J N c r e f s g : ℕ)
    (μ : ℕ → ℕ) : Prop where
  data : SupportData G A H Z T B U P n J N g
  support : MarkedSupportAt g
  scene : Scene G A H (creditSize J)
  small : SmallKernel (silentSpace H A.waiting) (creditSize J)
  range : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r
  index : 3 ≤ r
  width : P ≤ creditSize J
  joint : Joint e c (r-1)
  ordinary : LongAt After r c f s
  increasing : Monotone μ
  positive : ∀ h, 1 ≤ μ h
  cap : ∀ h, P+visitCap d P P ≤ μ h
  lower : ∀ h, selectionCost e 3 1 (creditSize J) ≤ μ h
  stored : ∀ h, let L := (creditSize J+1)*(creditSize J+1)
                selectionCost e 3 1 (L+L*Store.width h) ≤ μ h
  immediate : ∀ h, selectionCost f 3 1 (creditSize J+h) ≤ μ h

def trialWidth (d P s : ℕ) := elementary s (d+P)+1

def Response (G : List (Arc d)) (A : Chunk d) (H : Space d) (Z : Reservation d)
    (T : Finset (Fin d)) (x : Stock d) (B : Thresholds) (U : ℝ)
    (n J N c r s : ℕ) (μ : ℕ → ℕ) (D : Finset (Kind d P)) (w : List (View d P)) (i : ℕ) :=
  ∀ {a b : ℕ} (y : Stock d) (funds : List (Sponsor d P)) (σ : ℝ) (R : ℕ → ℕ),
    let V := silentSpace H A.waiting
    Region G A V Z T x B U n J D funds a b y w →
    1/2 + D.card*fraction J ≤ σ → σ ≤ 1 → Monotone R →
    PendingChoice G A (Z.part ((i:ℝ)/(N+1))) V T funds (w.length*fraction J)
      (σ • y) a b (scaled σ (moves (trail w))) c (r-1) μ R
      (i*trialWidth d P s) (i*(J+1))

open scoped Classical in
def TrialAnswers : Prop :=
  ∀ {d P n J N c r e f s g i : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (B : Thresholds) (U : ℝ)
    (μ : ℕ → ℕ) (D : Finset (Kind d P)) (τ : Kind d P)
    (gs hs : List (List (View d P))) (Y : View d P) (t : List (View d P))
    (Λ : Finset (GapLabel d P)),
    let tag := active (silentSpace H A.waiting) T x B D
    let us := (Y::t)::hs
    let answer := Response G A H Z T x B U n J N c r s μ
    TrialRules G A H Z T B U P n J N c r e f s g μ →
    Marked tag τ (gs++us) → Uses (gapLabel B τ) Λ (gs++us) →
    Greedy.Blocks (gapLabel B τ) Λ (T.card+2) us →
    (τ ∈ D → answer (D.erase τ) gs.flatten i) → answer D (t++hs.flatten) i →
    answer D (gs.flatten ++ Y::(t++hs.flatten)) (i+1)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
