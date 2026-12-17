import Statements.Optimization

/-! Earlier visits in the positive-distance case of HR §3.
At most one test per letter is spent before the optimization.
On failure the input through the tested visit is kept unchanged. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def EarlierAt (G : List (Arc d)) (A : Chunk d) (H : Space d) (T : Finset (Fin d))
    (P D J r c w k n : ℕ) (μ : ℕ → ℕ) :=
  ∀ {a b} {Z : Reservation d} {x} {cs : List (Visit d P)},
    Entry G A H Z P D J a b →
    let V := silentSpace H A.waiting
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ J+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) J →
    let β := gap V T x
    0 < β → Roof T x (moves cs) (selectionCost w 3 1 J * β) →
    travel T (moves cs) ≤ selectionCost w 3 1 J * β →
    ∀ R, Monotone R → ∃ us p, Changes T cs us p ∧
      Z.Choice G A V T x a b (moves us) c (r-1) μ R k n

def expanded (L : ℕ) := (L+1)*(L+1)

structure LetterRules (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (P D L e r c w k n : ℕ) (μ : ℕ → ℕ) : Prop where
  scene : Scene G A H L
  index : 3 ≤ r
  range : rankOn H A.waiting + rankOn (silentSpace H A.waiting) T ≤ 2*r
  inherited : Reservation.Inherited e c (r-1)
  increasing : Monotone μ
  positive : ∀ h, 1 ≤ μ h
  cap : ∀ h, P+visitCap d P P ≤ μ h
  stored : ∀ h, selectionCost e 3 1 (expanded L + expanded L * Store.width h) ≤ μ h
  earlier : EarlierAt G A H T P D (expanded L) r c w k n μ

def GapLetters : Prop :=
  ∀ {d P D a b L e r c w k n : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (μ R : ℕ → ℕ),
    let V := silentSpace H A.waiting
    LetterRules G A H T P D L e r c w k n μ → Entry G A H Z P D L a b →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    let β := gap V T x
    0 < β → Roof T x (moves cs) (selectionCost w 3 1 L * β) →
    travel T (moves cs) ≤ selectionCost w 3 1 L * β → Monotone R →
    Z.Choice G A V T x a b (moves cs) c (r-1) μ R (Fintype.card (Letter d P)+k)
      (n+(L+1))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
