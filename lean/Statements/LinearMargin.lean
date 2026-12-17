import Statements.Reversible

/-! If every active row peaks and all proper prices have large
linear margin, a single linear system suffices. Uniformity of the
price bounds in the requested fraction is important here. -/

namespace VASS.Ordinary.Raw

open Chain

variable {d : ℕ}

def distance (J : Journey d) :=
  Finset.univ.sup fun i : Fin d => ((J.finish.stock i : ℤ)-J.start.stock i).natAbs

def Price.Small (p : Price d) (M : ℕ) :=
  (∀ i, (p.row i).natAbs ≤ M) ∧ (∀ q, (p.potential q).natAbs ≤ M)

def NearBoundary (J : Journey d) (M H : ℕ) :=
  ∃ p : Price d, p.Proper J.graph ∧ p.Small M ∧
    H * p.total J.start J.finish ≤ distance J

def InteriorRule : Prop :=
  ∃ a c, ∀ {d : ℕ} (J : Journey d) (L H : ℕ),
    0 < L → d ≤ L → Served L J →
    let B := elementary c (L+H)
    (∃ A : Model d, ∀ R, A.Realizes J B R) ∨ ShallowAt J B ∨
      ∃ p : Price d, p.Proper J.graph ∧ p.Small (elementary a L) ∧
        (p.total J.start J.finish ≤ B ∨ H * p.total J.start J.finish ≤ distance J)

/-- The bound on the price coefficients can be chosen before
imposing any lower cutoff on the cost and any upper bound on the
fraction of the displacement it represents. -/
def BoundaryTest (a e t : ℕ) :=
  ∃ c, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
    0 < L → d ≤ L → Ready L (.visit J) → cycleRank J.graph = 3 →
    Residual J (elementary t L) → NearBoundary J (elementary a L) (elementary e L) →
    HasPorts J (elementary c L)

def BoundaryImplication : Prop :=
  ∃ a, ∀ e t, BoundaryTest a e t ↔ GapPorts 3

end VASS.Ordinary.Raw
