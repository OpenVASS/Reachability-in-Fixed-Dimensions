import Statements.CreditMarks

/-! Choosing common heights while keeping the pending payments.
The second alternative of a trial uses its own input and can
charge the storage cost at the lower end of its window. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer Outer.RankSelection

variable {d P : ℕ}

def PendingChoice (G : List (Arc d)) (A : Chunk d) (Z : Reservation d)
    (V : Space d) (T : Finset (Fin d)) (bs : List (Sponsor d P)) (δ : ℝ)
    (x : Stock d) (a b : ℕ) (m : List (Stock d)) (c j : ℕ) (μ R : ℕ → ℕ) (k n : ℕ) :=
  ∀ p q z, p + Scan.width d (k+z) ≤ q →
    ∃ i l, WindowLeft d p q z i l ∧
      PendingPlan G A Z V T bs δ x a b m c j (n*μ (R i)) (μ (R i)) (R l)

def PendingTrial : Prop :=
  ∀ {d P a b c j k n t : ℕ} (G : List (Arc d)) (A : Chunk d) (Z : Reservation d)
    (V : Space d) (T : Finset (Fin d)) (bs : List (Sponsor d P)) (δ : ℝ)
    (x : Stock d) (m : List (Stock d)) (μ R : ℕ → ℕ),
    Monotone R →
    (∀ S : ℕ → ℕ, Monotone S → (∀ i, AllRaised G A (S i) t) →
      PendingChoice G A Z V T bs δ x a b m c j μ S k n) →
    (∀ S : ℕ → ℕ, Monotone S → ¬ AllRaised G A (S 0) t →
      PendingChoice G A Z V T bs δ x a b m c j μ S k n) →
    PendingChoice G A Z V T bs δ x a b m c j μ R (k+1) n

def PendingFailure : Prop :=
  ∀ {d P a b c e r L N n : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (bs : List (Sponsor d P)) (δ σ : ℝ)
    (x : Stock d) (m : List (Stock d)) (μ R : ℕ → ℕ),
    let V := silentSpace H A.waiting
    let U := (L+1)*(L+1)
    3 ≤ r → Joint e c (r-1) → Scene G A H L → SmallKernel V L →
    rankOn H A.waiting + rankOn V T ≤ 2*r → N ≤ L → 1 ≤ n → n ≤ N+1 →
    0 ≤ δ → 0 < σ → σ ≤ 1 → b ≤ A.word.length → ¬ AllRaised G A (R 0) b →
    OfferedList G A a b m → Paid T x m → Z.Ready G A V T x a b m L →
    Monotone R → Monotone μ → (∀ h, selectionCost e 3 1 (U+U*Store.width h) ≤ μ h) →
    PendingChoice G A (Z.part ((n:ℝ)/(N+1))) V T bs δ (σ • x) a (b+1)
      (scaled σ m) c (r-1) μ R 0 1

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
