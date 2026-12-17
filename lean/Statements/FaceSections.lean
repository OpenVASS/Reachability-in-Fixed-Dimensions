import Statements.FaceResidual
import Statements.PaidSections

/-! TM §§2 and 4. The residual of the two passes lies on the
outside face. The selected prefix has a bound on every physical
row, including rows omitted from the immediate ordinary call. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

def FaceSections : Prop :=
  ∃ c, ∀ {d P B n a b j k K : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T R : Finset (Fin d)) (x : Stock d) (cs vs es : List (Visit d P))
    (J : Letter d B) (m : List (Stock d)) (s r : ℝ),
    let E := elementary c (d+n+P+B)
    cycleSpace G ≤ H → Subcones J (cs++vs++es) → Budget J m (moves (cs++vs++es)) →
    1 ≤ K → PhysicalRetention G A P T K → R ⊆ T →
    Visits G A a b cs → Visits G A b j vs → Visits G A j k es →
    (cs++vs++es).length ≤ n → Ledger.Paid T x (moves (cs++vs++es)) →
    0 ≤ r → r ≤ s → Ceiling R x (cs++vs++es) s → mass T x ≤ s →
    mass T (x+(moves (cs++vs++es)).sum) ≤ s →
    ∃ ds f g p q t, Sections G A T R n K E a b x s cs vs es ds f g p q t ∧
      Face (silentSpace H A.waiting) (fees J) (allowance m) r (allowance t)

def FaceBlock : Prop :=
  ∃ c c', ∀ {d P B n a b j k l K : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T R D : Finset (Fin d)) (x : Stock d) (cs us es vs : List (Visit d P))
    (Ω : Finset (Letter d P)) (J : Letter d B) (p : List (Stock d)) (s α r : ℝ),
    let E := elementary c (d+n+P+B)
    let U := elementary c' (d+n+columnBound d P)
    let F := smallFee d n K E
    let L := ((requestCost d K n + F:ℕ):ℝ) + F
    let h := x+(moves (cs++us++es)).sum
    cycleSpace G ≤ H → Subcones J (cs++us++es) → Budget J p (moves (cs++us++es)) →
    1 ≤ K → PhysicalRetention G A P R K → D ⊆ R → R ⊆ T →
    Visits G A a b cs → Visits G A b j us → Visits G A j k es → Visits G A k l vs →
    (cs++us++es++vs).length ≤ n → Ledger.Paid T x (moves (cs++us++es++vs)) →
    Greedy.Uses Visit.letter Ω (cs++us) → Greedy.Uses Visit.letter Ω vs →
    Greedy.Complete Visit.letter Ω T.card us → Greedy.Full Visit.letter Ω es →
    0 ≤ α → α ≤ 1 → 0 ≤ r → r ≤ s → Ceiling D x (cs++us++es) s →
    mass R x ≤ s → mass R h ≤ s →
    (∀ i ∈ T \ R, L*s + α*h i ≤ x i ∧ 2*(L*s) + α*h i ≤ h i) →
    (∀ i ∈ R \ D, ∃ ys, ys <+: vs ∧ U * (U*(F:ℝ)+1)*s ≤ α * (h+(moves ys).sum) i) →
    ∃ fs m t u, PaidBlock G A T R D a b x cs us es vs fs m t u ∧
      Face (silentSpace H A.waiting) (fees J) (allowance p) r (allowance u) ∧
      travel Finset.univ (moves fs) ≤ L*s

end VASS.Ordinary.Raw.Terminal.Redemption
