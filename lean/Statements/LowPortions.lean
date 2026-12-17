import Statements.WeightedTotals

/-! OT Proposition 4 and FE Lemma 4. Normalize a long
low-to-low passage by its own variation. The weighted
maximum is then at most twice the distance, even when the
unweighted maximum is very large. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def OneMaximum (T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (β : ℝ) (K : ℕ) :=
  ∀ (M F : ℝ) (q : List (Stock d)), 0 ≤ M → Intervals T M x p q F →
    travel T q ≤ K * (M + F + β)

def Away (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (β : ℝ) (H : ℕ) :=
  ∀ u, u <+: p → H*β < mass T (x+u.sum) →
    ∀ R ⊆ T, rankOn V R = rankOn V T → β ≤ mass R (x+u.sum)

def lengthCap (H K : ℕ) := 4*(K+1)*H+1

def pieceCap (d H K : ℕ) := (2*d*lengthCap H K+6)*(6*K+1)

def LowPortions : Prop :=
  ∀ {d H K : ℕ} (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (β : ℝ),
    T.Nonempty → 0 < β → Ledger.Paid T x p → Ledger.Floor T x p β →
    Away V T x p β H → OneMaximum T x p β K →
    ∃ n ≤ pieceCap d H K, Pieces V T β x p n

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
