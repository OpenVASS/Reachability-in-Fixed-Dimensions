import Statements.FacePair

/-! TM §3. A residual in the outside face is paid at a marked
visit by changing half the visit's allowance. The account still
has the original physical total and variation promises. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

def OrientPair : Prop :=
  ∀ {d : ℕ} (V : Space d) (D R : Finset (Fin d)) (x y z : Stock d),
    R ⊆ D → rankOn V R + 1 = rankOn V D → x ∈ V → y ∈ V → z ∈ V →
    (∀ i ∈ R, x i = y i) → (∃ i ∈ D, 1 ≤ |x i-y i|) → (∀ i ∈ R, z i = 0) →
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ travel Finset.univ [z] ∧
      ((∀ i ∈ D, (θ • x) i = (θ • y + z) i) ∨
       (∀ i ∈ D, (θ • y) i = (θ • x + z) i))

def PoolExchange : Prop :=
  ∃ e, ∀ {d P : ℕ} (V : Space d) (D R T : Finset (Fin d)) (I : Letter d P)
    (Z : Reservation d) (x : Stock d) (m p t : List (Stock d)) (r : ℝ),
    (∀ w, I.admits w → w ∈ V) → (∀ w, I.admits w → Z.cone.admits w) →
    rowBound d Z.width ≤ rowBound d P → I.admits p.sum → Budget Z.cone m p →
    Z.cone.admits Z.deposit.sum →
    Share V Z.older D (fees Z.cone) x (allowance m) (allowance Z.deposit)
      Z.credit Z.share Z.limit →
    R ⊆ D → rankOn V R + 1 = rankOn V D →
    T ⊆ D → r = gap V T x → 0 < r → ¬ DeterminesAt V D R I p r →
    Face V (fees Z.cone) (allowance m) r (allowance t) → (∀ i ∈ R, t.sum i = 0) →
    let K := elementary e (d+P)+2
    4*(K : ℝ)*travel Finset.univ t ≤ Z.share*Z.limit*r →
    ∃ h, I.admits h ∧ Z.Settles V D (scaled (1/2) p ++ t) [h] ∧
      ∀ i ∈ D, h i = ((scaled (1/2) p).sum + t.sum) i

end VASS.Ordinary.Raw.Terminal.Redemption
