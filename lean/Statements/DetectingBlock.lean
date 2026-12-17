import Statements.DetectingTests

/-! RD §3 on one repeated sequence. At full tested rank the
long residual has zero physical sum. The new prefix therefore
admits an ordinary call on the smaller set of tests. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P : ℕ}

structure Replacement (G : List (Arc d)) (A : Chunk d) (T R : Finset (Fin d))
    (x : Stock d) (a b : ℕ) (m : List (Stock d)) (F : Visit d P)
    (fs ds : List (Visit d P)) (p : List (Stock d)) : Prop where
  before : Visits G A a F.first fs
  pools : PoolsAt G A fs
  after : Visits G A F.first b (F::ds)
  assigned : Assigned Visit.letter Letter.generates (F::ds) p
  paid : Ledger.Paid R x (moves fs)
  free : FreeOrder (T \ R) x (moves fs)
  full : Ledger.Paid T x (moves fs++p)
  account : Preserves m (moves fs++p)

def DetectingBlock : Prop :=
  ∃ c, ∀ {d P n K a b L ℓ : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (B : Thresholds) (T R : Finset (Fin d)) (x : Stock d)
    (cs us es vs : List (Visit d P)) (F E : Visit d P) (Ω : Finset (Letter d P))
    (U H₀ : ℝ),
    let C := elementary c (d+supportSize d n+P+1+K)
    let V := silentSpace H A.waiting
    let ys := cs++(F::us)++(E::es)
    let ws := ys++vs
    let h := x+(moves ys).sum
    cycleSpace G ≤ H → 1 ≤ K → PhysicalRetention G A P R K →
    Visits G A a b ws → PoolsAt G A ws → LetterBlocks n ws →
    Greedy.Uses Visit.letter Ω ws → T.Nonempty →
    Greedy.Complete Visit.letter Ω T.card (F::us) → Greedy.Full Visit.letter Ω (E::es) →
    Ledger.Paid T x (moves ws) → R ⊆ T → Detects V R →
    B.Valid d C L U H₀ → mass R x ≤ B.small ℓ 0 → mass R h ≤ B.small ℓ 0 →
    (∀ i ∈ T \ R, B.high ℓ ≤ x i ∧ B.high ℓ ≤ h i ∧ h i ≤ U) →
    Repeated B ℓ R x ys vs →
    ∃ fs ds p, fs.length ≤ n ∧ (F::ds).length ≤ supportSize d n ∧
      Replacement G A T R x a b (moves ws) F fs ds p

def DetectingPayment : Prop :=
  ∀ {d P a b c j k L h : ℕ} (G : List (Arc d)) (A : Chunk d) (T R : Finset (Fin d))
    (x : Stock d) (m p : List (Stock d)) (F : Visit d P) (fs ds : List (Visit d P)),
    Replacement G A T R x a (b+1) m F fs ds p →
    AllRaised G A h F.last → 1 ≤ L → P+visitCap d P P ≤ L →
    RankSelection.Plan G A R x a F.first (moves fs) c j k L h →
    RankSelection.Plan G A T x a b m c j (k+(F::ds).length) L h

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
