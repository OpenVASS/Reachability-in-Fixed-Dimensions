import Statements.RealDual
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! WA B.2. A time has several simultaneous options and a cut
is the number of elapsed times. The universe of options can be
infinite. The same finite plan works for every finite enlargement,
but its price certificate can depend on the enlargement. -/

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}

structure Step (n : ℕ) (I J : Type) where
  time : Fin n
  change : I → ℝ
  pay : J → ℝ
  cost : ℝ

structure Job (n : ℕ) (I J : Type) where
  start : I → ℝ
  request : I → ℝ
  budget : J → ℝ
  legal : Step n I J → Prop

def Job.need (P : Job n I J) (h : ℕ) : I → ℝ := if h = n then P.request else 0

def Job.stock [Fintype K] (P : Job n I J) (v : K → Step n I J) (x : K → ℝ)
    (h : ℕ) (i : I) :=
  P.start i + ∑ k, if (v k).time.val < h then x k * (v k).change i else 0

def usage [Fintype K] (v : K → Step n I J) (x : K → ℝ) (j : J) :=
  ∑ k, x k * (v k).pay j

def cost [Fintype K] (v : K → Step n I J) (x : K → ℝ) (h : ℕ) :=
  ∑ k, if (v k).time.val < h then x k * (v k).cost else 0

structure Plan [Fintype K] (P : Job n I J) (v : K → Step n I J) (x : K → ℝ) : Prop where
  legal : ∀ k, P.legal (v k)
  nonneg : 0 ≤ x
  paid : ∀ h ≤ n, P.need h ≤ P.stock v x h
  fees : usage v x ≤ P.budget

def price (m : Fin (n+1) → I → ℝ) (t : ℕ) (i : I) :=
  ∑ h, if t < h.val then m h i else 0

def profit [Fintype I] [Fintype J] (m : Fin (n+1) → I → ℝ) (a : J → ℝ)
    (v : Step n I J) :=
  price m v.time ⬝ᵥ v.change - a ⬝ᵥ v.pay

def revenue [Fintype I] [Fintype J] [Fintype K] (v : K → Step n I J) (x : K → ℝ)
    (m : Fin (n+1) → I → ℝ) (a : J → ℝ) (h : ℕ) :=
  ∑ k, if (v k).time.val < h then x k * profit m a (v k) else 0

def stockGap [Fintype I] [Fintype K] (P : Job n I J) (v : K → Step n I J)
    (x : K → ℝ) (m : Fin (n+1) → I → ℝ) :=
  ∑ h : Fin (n+1), m h ⬝ᵥ (P.stock v x h - P.need h)

structure Certificate [Fintype I] [Fintype J] [Fintype K]
    (P : Job n I J) (v : K → Step n I J) (x : K → ℝ)
    (m : Fin (n+1) → I → ℝ) (a : J → ℝ) (η : ℝ) : Prop where
  cuts : 0 ≤ m
  fees : 0 ≤ a
  control : ∀ k, profit m a (v k) ≤ (v k).cost
  gap : (cost v x n - revenue v x m a n) + stockGap P v x m +
    a ⬝ᵥ (P.budget - usage v x) ≤ η

def Solvable (P : Job n I J) :=
  ∃ (K : Type) (_ : Fintype K) (v : K → Step n I J) (x : K → ℝ), Plan P v x

def TimedPrices : Prop :=
  ∀ {n : ℕ} {I J : Type} [Fintype I] [Fintype J] (P : Job n I J) (η : ℝ),
    (∀ z, P.legal z → 0 ≤ z.cost) → Solvable P → 0 < η →
    ∃ (K : Type) (_ : Fintype K) (v : K → Step n I J) (x : K → ℝ), Plan P v x ∧
      ∀ {D : Type} [Fintype D] (w : D → Step n I J), (∀ j, P.legal (w j)) →
        ∃ m a, Certificate P v x m a η ∧ (∀ j, profit m a (w j) ≤ (w j).cost) ∧
          (∀ t, 0 ≤ price m t) ∧ Antitone (price m) ∧ stockGap P v x m ≤ η ∧
          ∀ h, cost v x h ≤ revenue v x m a h + η

end VASS.Linear.Timeline
