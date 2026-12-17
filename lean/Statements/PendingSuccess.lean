import Statements.MergePeaks

/-! RR §5.3 on a successful proposal. Discharge all payments
to the first pool and pass the other obligations to the caller.
The two assignments use one choice of windows at every depth. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.RankSelection

variable {d P : ℕ}

def PendingService (G : List (Arc d)) (A : Chunk d) (Z : Reservation d)
    (V : Space d) (T : Finset (Fin d)) (bs : List (Sponsor d P)) (δ : ℝ)
    (x : Stock d) (a b : ℕ) (p : List (Stock d)) (M h n : ℕ) :=
  ∃ t, AtPeaks G A M h a b t ∧ t.length ≤ n ∧
    Pending Z V T bs δ x p (t.map Site.move)

def PendingPlan (G : List (Arc d)) (A : Chunk d) (Z : Reservation d)
    (V : Space d) (T : Finset (Fin d)) (bs : List (Sponsor d P)) (δ : ℝ)
    (x : Stock d) (a b : ℕ) (p : List (Stock d)) (c j k L h : ℕ) :=
  NestedWindows d c j k L h (fun M t => PendingService G A Z V T bs δ x a b p M t (k*M^j))

def PendingSuccess : Prop :=
  ∀ {d P a b c j k n L h : ℕ} (G : List (Arc d)) (A : Chunk d) (Z : Reservation d)
    (V : Space d) (T R : Finset (Fin d)) (x : Stock d)
    (bs : List (Sponsor d P)) (B : Sponsor d P) (cs fs ds : List (Visit d P))
    (δ σ β α ε M : ℝ),
    let F := B.visit
    0 ≤ δ → δ ≤ 1/2 → 1/2 ≤ σ → 0 ≤ β → 0 ≤ α → 0 ≤ ε →
    (∀ i ∈ R, B.cap i = 0) → (∀ i ∈ T \ R, B.cap i ≤ β*M) →
    1 ≤ L → P+visitCap d P P ≤ L → Visits G A F.first (b+1) (F::ds) →
    AllRaised G A h F.last →
    Protection G A V (Z.part α) T R a F.first x cs fs F ds β M →
    Plan G A R x a F.first (moves fs) c j k L h →
    PendingPlan G A (Z.part ε) V T (B::bs) δ (σ • x) a F.first
      (scaled σ (moves cs)) c j n L h →
    PendingPlan G A (Z.part (α+ε)) V T bs δ ((β+σ) • x) a b
      (scaled (β+σ) (moves (cs++F::ds))) c j (k+n+(F::ds).length) L h

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
