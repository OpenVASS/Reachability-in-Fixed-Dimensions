import Statements.PackPeaks

/-! A supporting interval for RR §4.2. Choose the cost of
protecting a prefix using only the original visit count.
An echo in the last group suffices for the peak hypothesis. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P : ℕ}

def supportSize (d n : ℕ) := (2*d+4)*(n+1)

def Seen (i : Fin d) (x : Stock d) (cs : List (Visit d P)) (s : ℝ) :=
  ∃ us, us <+: cs ∧ s ≤ (x+(moves us).sum) i

def Repeated (B : Thresholds) (ℓ : ℕ) (R : Finset (Fin d)) (x : Stock d)
    (ys vs : List (Visit d P)) :=
  ∀ i ∈ R, ∀ j ≤ d+1, Seen i x ys (B.small ℓ j) →
    Seen i (x+(moves ys).sum) vs (B.small ℓ j)

def PackedSupport : Prop :=
  ∃ c, ∀ {d P n K a b L N ℓ : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (B : Thresholds) (T R S : Finset (Fin d)) (x : Stock d)
    (cs us es vs : List (Visit d P)) (F E : Visit d P) (Ω : Finset (Letter d P))
    (r β U H₀ : ℝ),
    let C := elementary c (d+supportSize d n+P+Z.width+K)
    let V := silentSpace H A.waiting
    let ys := cs++(F::us)++(E::es)
    let ws := ys++vs
    let h := x+(moves ys).sum
    cycleSpace G ≤ H → 1 ≤ K → PhysicalRetention G A P R K →
    Visits G A a b ws → PoolsAt G A ws → LetterBlocks n ws →
    Greedy.Uses Visit.letter Ω ws → T.Nonempty →
    Greedy.Complete Visit.letter Ω T.card (F::us) → Greedy.Full Visit.letter Ω (E::es) →
    Subcones Z.cone ws → rowBound d Z.width ≤ rowBound d P →
    Z.Ready G A V T x a (b-1) (moves ws) N →
    Paid T x (moves ws) → travel Finset.univ (moves ws) ≤ U →
    R ⊆ T → rankOn V R + 1 = rankOn V T → S ⊆ T → r = gap V S x →
    0 < r → ¬ DeterminesAt V T R E.letter E.moves r →
    r ≤ B.small ℓ 0 → 0 ≤ β → (C:ℝ) * (β*U) ≤ Z.share*Z.limit*r →
    B.Valid d C L U H₀ → mass R x ≤ B.small ℓ 0 → mass R h ≤ B.small ℓ 0 →
    (∀ i ∈ T \ R, B.high ℓ ≤ x i ∧ B.high ℓ ≤ h i ∧ h i ≤ U) →
    Repeated B ℓ R x ys vs →
    ∃ qs fs ds, moves qs = moves cs ∧ moves (qs++F::ds) = moves ws ∧
      fs.length ≤ n ∧ (F::ds).length ≤ supportSize d n ∧
      Visits G A F.first b (F::ds) ∧
      Protection G A V Z T R a F.first x qs fs F ds β (B.high ℓ)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
