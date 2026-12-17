import Statements.ParallelPool

/-! Theorem 1 of TM. The small part can apply the ordinary
selection rule on the retained prefix. Every result of this call
leaves the required stock on all omitted tests. The tail includes
the prescribed correction at its first position. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P : ℕ}

structure Protection (G : List (Arc d)) (A : Chunk d) (V : Space d) (Z : Reservation d)
    (T R : Finset (Fin d)) (a b : ℕ) (x : Stock d)
    (cs fs : List (Visit d P)) (F : Visit d P) (ds : List (Visit d P)) (β M : ℝ) : Prop where
  visits : Visits G A a b fs
  aligned : Aligned cs fs
  pools : PoolsAt G A fs
  paid : Ledger.Paid R x (moves fs)
  reserve : ∀ t, Preserves (moves fs) t → ∀ u, u <+: t →
    ∀ i ∈ T \ R, M/2 ≤ x i + u.sum i
  tail : ParallelTail V T Z x cs fs F ds β

def PrefixSupport : Prop :=
  ∃ c, ∀ {d P n K a b j k l : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T R D S : Finset (Fin d)) (x : Stock d)
    (cs us es vs : List (Visit d P)) (F E : Visit d P) (Ω : Finset (Letter d P))
    (m : List (Stock d)) (r s α β M U : ℝ),
    let C := elementary c (d+n+P+Z.width+K)
    let V := silentSpace H A.waiting
    let ys := cs++(F::us)++(E::es)
    let ws := ys++vs
    let h := x+(moves ys).sum
    cycleSpace G ≤ H → 1 ≤ K → PhysicalRetention G A P R K →
    Visits G A a b cs → Visits G A b j (F::us) → Visits G A j k (E::es) →
    Visits G A k l vs → PoolsAt G A cs → ws.length ≤ n →
    Greedy.Uses Visit.letter Ω (cs++(F::us)) → Greedy.Uses Visit.letter Ω vs →
    Greedy.Complete Visit.letter Ω T.card (F::us) → Greedy.Full Visit.letter Ω (E::es) →
    Subcones Z.cone ws → rowBound d Z.width ≤ rowBound d P →
    Budget Z.cone m (moves ws) → Z.cone.admits Z.deposit.sum →
    Share V Z.older T (fees Z.cone) x (allowance m) (allowance Z.deposit)
      Z.credit Z.share Z.limit →
    Ledger.Paid T x (moves ws) → travel Finset.univ (moves ws) ≤ U →
    D ⊆ R → R ⊆ T → rankOn V R + 1 = rankOn V T → S ⊆ T → r = gap V S x →
    0 < r → ¬ DeterminesAt V T R E.letter E.moves r →
    r ≤ s → 0 ≤ α → α ≤ 1 → 0 ≤ β → C * (β*U) ≤ Z.share*Z.limit*r →
    C * s ≤ M → α*U ≤ M/4 → mass R x ≤ s → mass R h ≤ s →
    (∀ i ∈ T \ R, M ≤ x i ∧ M ≤ h i ∧ h i ≤ U) → Ceiling D x ys s →
    (∀ i ∈ R \ D, ∃ ts, ts <+: vs ∧ C*s ≤ α * (h+(moves ts).sum) i) →
    ∃ fs, Protection G A V Z T R a b x cs fs F (us++(E::es)++vs) β M

end VASS.Ordinary.Raw.Terminal.Redemption
