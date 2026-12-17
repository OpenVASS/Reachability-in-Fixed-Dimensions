import Statements.Band
import Statements.Upper

/-! The extra tests of the direction lemma can be included at each
bottom scale. Their inputs do not include the old activation heights. -/

namespace VASS.Scan

open Linear Ordinary

/-- The common ceiling can pay for simultaneous requests, and the
whole sequence still fits one call at the next index. d counts the
sites, m the level equations, p the groups, x the initial data. -/
def ScaleBound : Prop :=
  ∀ b, ∃ c, ∀ (k d m p x t : ℕ) (request : ℕ → ℕ), 2 ≤ k →
    (∀ u, request u ≤ (F k)^[b] (max t u)) →
    ∃ R : ℕ → ℕ, StrictMono R ∧ d+m+p+x ≤ R 0 ∧
      (∀ l, threshold d m (R l) < R (l+1) ∧ request (R l) < R (l+1)) ∧
      R (width d (p*d+4)) ≤ cutoff (k+1) c (d+m+p+x+t)

end VASS.Scan
