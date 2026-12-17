import Statements.CriticalRenewal

/-! The first retention in RR §2, using the travel bound already
available in HR (8). A new movement at each old position can only
increase the stock on the tests. This protects all the required
subset floors simultaneously. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Outer Outer.RankSelection Retain

variable {d P : ℕ}

def Dominates (T : Finset (Fin d)) (m u : List (Stock d)) :=
  List.Forall₂ (fun v w => ∀ i ∈ T, v i ≤ w i) m u

structure Kept (T : Finset (Fin d)) (K : ℕ) (C D : Visit d P) : Prop where
  first : C.first = D.first
  last : C.last = D.last
  letter : C.letter = D.letter
  budget : Budget C.letter C.moves D.moves
  improves : Dominates T C.moves D.moves
  physical : travel Finset.univ D.moves ≤ K * travel T C.moves

def PointRetention : Prop :=
  ∃ e, ∀ {d L P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (C : Visit d P),
    Scene G A H L → P ≤ L → C.Valid G A →
    ∃ D, D.Valid G A ∧ Kept T (selectionCost e 3 1 L) C D

def FirstRetention : Prop :=
  ∃ e, ∀ {d L P a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (β : ℝ),
    Scene G A H L → P ≤ L → Visits G A a b cs → PoolsAt G A cs →
    Ledger.Paid T x (moves cs) →
    RankFloor (silentSpace H A.waiting) T x (moves cs) β →
    let K := selectionCost e 3 1 L
    ∃ ds r, Visits G A a b ds ∧ PoolsAt G A ds ∧
      List.Forall₂ (Kept T K) cs ds ∧ Changes T cs ds r ∧
      Ledger.Paid T x (moves ds) ∧ RankFloor (silentSpace H A.waiting) T x (moves ds) β ∧
      travel Finset.univ (moves ds) ≤ K * travel T (moves cs)

end VASS.Ordinary.Raw.Terminal.Redemption
