import Statements.PointRetention
import Statements.SignedRays

/-! OT Lemma 2. A single pair of integral movements works in both
the letter and the outside reservation. The costs are independent
of the distance, the allowance and the assigned fraction. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Outer Outer.RankSelection Retain

variable {d P B : ℕ}

def DeterminesAt (V : Space d) (D R : Finset (Fin d)) (I : Letter d P)
    (m : List (Stock d)) (r : ℝ) :=
  ∀ v w, Face V (fees I) (allowance m) r v → Face V (fees I) (allowance m) r w →
    (∀ i ∈ R, v.1 i = w.1 i) → ∀ i ∈ D, v.1 i = w.1 i

structure Draw (V : Space d) (I : Letter d P) (Z : Reservation d)
    (m p : List (Stock d)) (r : ℝ) (K : ℕ) (x : Stock d) : Prop where
  integral : IntegralChange x
  cost : travel Finset.univ [x] ≤ K
  localFace : Face V (fees I) (allowance p) r (allowance [x])
  outerFace : Face V (fees Z.cone) (allowance m) r (allowance [x])
  localBudget : ∀ θ σ : ℝ, 0 ≤ θ → 0 ≤ σ → θ*K ≤ σ*r → Budget I (scaled σ p) [θ • x]
  outerBudget : ∀ θ : ℝ, 0 ≤ θ → θ*K ≤ Z.share*r → Budget Z.cone Z.deposit [θ • x]

def FacePair : Prop :=
  ∃ c, ∀ {d P : ℕ} (V : Space d) (D R T : Finset (Fin d)) (I : Letter d P)
    (Z : Reservation d) (x : Stock d) (m p : List (Stock d)) (r : ℝ),
    (∀ w, I.admits w → w ∈ V) → (∀ w, I.admits w → Z.cone.admits w) →
    rowBound d Z.width ≤ rowBound d P → I.admits p.sum → Budget Z.cone m p →
    Z.cone.admits Z.deposit.sum →
    Share V Z.older D (fees Z.cone) x (allowance m) (allowance Z.deposit)
      Z.credit Z.share Z.limit →
    T ⊆ D → r = gap V T x → 0 < r → ¬ DeterminesAt V D R I p r →
    let K := elementary c (d+P)+2
    ∃ v w, Draw V I Z m p r K v ∧ Draw V I Z m p r K w ∧
      (∀ i ∈ R, v i = w i) ∧ (∃ i ∈ D, 1 ≤ |v i-w i|)

def CommonRows : Prop :=
  ∀ {d P B : ℕ} (I : Letter d P) (J : Letter d B),
    (∀ w, I.admits w → J.admits w) → rowBound d B ≤ rowBound d P →
    ∀ j, ∃ i, fees I i = fees J j

end VASS.Ordinary.Raw.Terminal.Redemption
