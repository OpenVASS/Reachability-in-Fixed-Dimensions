import Statements.TimedPrices

/-! Failed floor requests in a single finite return program. The old
weights are arbitrary feasible weights with the prescribed exact exit. -/
namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Matrix VASS.Linear.Timeline

variable {n : ℕ} {I J K : Type} [Fintype K]

def cutMass (P : Job n I J) (v : K → Step n I J) (x : K → ℝ)
    (R : Finset I) (h : Fin (n+1)) : ℝ :=
  ∑ i ∈ R, P.stock v x h i

def Holds (P : Job n I J) (v : K → Step n I J) (R : Finset I)
    (S : Finset (Fin (n+1))) (b : ℝ) : Prop :=
  ∃ x, Plan P v x ∧ P.stock v x n = P.request ∧ ∀ h ∈ S, b ≤ cutMass P v x R h

def stockPrice (z : I → ℝ) (m : Fin (n+1) → I → ℝ) (t : ℕ) : I → ℝ :=
  z - price m t

variable [Fintype I] [Fintype J]

def pairing (z : I → ℝ) (m : Fin (n+1) → I → ℝ) (a : J → ℝ) (v : Step n I J) : ℝ :=
  stockPrice z m v.time ⬝ᵥ v.change + a ⬝ᵥ v.pay

structure Prices (P : Job n I J) (v : K → Step n I J) (x : K → ℝ)
    (z : I → ℝ) (m : Fin (n+1) → I → ℝ) (a : J → ℝ) (b : ℝ) : Prop where
  cuts : 0 ≤ m
  fees : 0 ≤ a
  options : ∀ k, 0 ≤ pairing z m a (v k)
  charge : (∑ k, x k * pairing z m a (v k)) + stockGap P v x m ≤ b

def ForcedLowPrices : Prop :=
  ∀ {n : ℕ} {I J K Q : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype Q]
    (P : Job n I J) (v : K → Step n I J) (x : K → ℝ) (R : Finset I)
    (S : Q → Finset (Fin (n+1))) (b : ℝ),
    Plan P v x → P.stock v x n = P.request →
    (∀ q h, h ∈ S q → h.val < n) →
    (∀ q, ¬ Holds P v R (S q) b) →
    ∃ z m a, Prices P v x z m a (4 * Fintype.card Q * b) ∧
      ∀ q i, i ∈ R → 4 ≤ ∑ h ∈ S q, m h i

end VASS.Ordinary.Raw.Terminal.Redemption.FL
