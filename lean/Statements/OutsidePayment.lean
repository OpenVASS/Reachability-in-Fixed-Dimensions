import Statements.DetectingWord

/-! Outside returns in HR §§3.1–3.3. A zero draw can pay
the difference between the old word and an optimized one.
It is free if it vanishes on all older tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

structure Revision (Z : Reservation d) (V : Space d) (T : Finset (Fin d))
    (p q : List (Stock d)) (δ : ℝ) : Prop where
  budget : Budget Z.cone p q
  silent : p.sum-q.sum ∈ V
  fixed : ∀ i ∈ T, (p.sum-q.sum) i = 0
  charge : (∀ i ∈ Z.older, (p.sum-q.sum) i = 0) ∨
    travel Finset.univ [p.sum-q.sum] ≤ δ

def OutsidePayment : Prop :=
  ∀ {d a b c j k L h : ℕ} (G : List (Arc d)) (A : Chunk d)
    (Z : Reservation d) (V : Space d) (T : Finset (Fin d))
    (x : Stock d) (p q : List (Stock d)) (α : ℝ),
    Z.Funded T → 0 ≤ α → α ≤ 1 →
    Revision Z V T p q ((1-α)*Z.limit*Z.credit) →
    (Z.part α).Plan G A V T x a b q c j k L h →
    Z.Plan G A V T x a b p c j k L h

def OutsideRestore : Prop :=
  ∀ {d a b c j k L h : ℕ} (G : List (Arc d)) (A : Chunk d)
    (Z : Reservation d) (V : Space d) (T R : Finset (Fin d))
    (x : Stock d) (p : List (Stock d)),
    T ⊆ Z.older → R ⊆ T → rankOn V R = rankOn V T → FreeOrder (T \ R) x p →
    Z.Plan G A V R x a b p c j k L h →
    Z.Plan G A V T x a b p c j k L h

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
