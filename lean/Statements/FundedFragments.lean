import Statements.FragmentCredit

/-! Leaves of RR §4.1. Ordered fragments may share an endpoint.
If two ranks are lost the ordinary rule suffices. Otherwise
a qualifying sponsor backs the smaller reserved call. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer Outer.RankSelection

variable {d P : ℕ}

structure Reservation.Funded (Z : Reservation d) (T : Finset (Fin d)) : Prop where
  subset : T ⊆ Z.older
  funds : Z.cone.admits Z.deposit.sum
  limit : 0 ≤ Z.limit
  credit : 0 ≤ Z.credit

namespace Plain

def Financed (V : Space d) (T : Finset (Fin d)) (x : Stock d) (bs : List (Sponsor d P))
    (δ : ℝ) (L : ℕ) (y : Stock d) (F : Visit d P) :=
  ∃ R ⊆ T, FreeOrder (T \ R) y F.moves ∧
    (rankOn V R + 2 ≤ rankOn V T ∨
      (rankOn V R + 1 ≤ rankOn V T ∧
        ∃ B ∈ bs, ∃ r ρ : ℝ, Qualifies V x F B.visit ∧ Rating V T R x F r ∧
          0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ (L+1 : ℝ)*ρ ∧
          ∀ i ∈ T \ R, ρ*r ≤ δ*B.cap i))

inductive InOrder (G : List (Arc d)) (A : Chunk d) (f : Stock d → Visit d P → Prop) :
    Stock d → ℕ → ℕ → List (Visit d P) → Prop
  | nil {y a b} : a ≤ b → InOrder G A f y a b []
  | cons {y a b} {F : Visit d P} {fs} : a ≤ F.first → F.Valid G A → f y F →
      InOrder G A f (y+F.moves.sum) F.last b fs → InOrder G A f y a b (F::fs)

def FundedFragments : Prop :=
  ∀ {d P L a b c e j X h : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x y : Stock d)
    (bs : List (Sponsor d P)) (fs : List (Visit d P)) (δ σ : ℝ),
    let V := silentSpace H A.waiting
    Joint e c j → Scene G A H L → SmallKernel V L →
    rankOn H A.waiting + rankOn V T ≤ 2*j+2 → Z.Funded T → y-x ∈ V →
    P ≤ L → 0 < σ → σ ≤ 1 → 0 < δ → δ ≤ 1 → 1 ≤ (L+1 : ℝ)*δ →
    InOrder G A (Financed V T x bs δ L) y a b fs →
    Ledger.Paid T y (moves fs) → selectionCost e 3 1 L ≤ X →
    PendingPlan G A Z V T bs (fs.length*δ) (σ • y) a b
      (scaled σ (moves fs)) c j (fs.length*X) X h

end Plain
end VASS.Ordinary.Raw.Terminal.Redemption
