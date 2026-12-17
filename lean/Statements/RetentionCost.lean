import Statements.ReversePayment

/-! WA B. The price estimate (B.3) is the only additional hypothesis
in this implication. The exercise of options at a time is simultaneous.
The plan returned for the exit request also protects every earlier cut. -/

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}

def size [Fintype I] (s : I → ℝ) := ∑ i, s i

def motion [Fintype I] [Fintype K] (v : K → Step n I J) (x : K → ℝ) (h : ℕ) :=
  ∑ k, if (v k).time.val < h then x k * ∑ i, |(v k).change i| else 0

def PriceTests [Fintype I] [Fintype J] [Fintype K] (v : K → Step n I J)
    (w : D → Step n I J) (B C : ℝ) :=
  ∀ (h : ℕ) (F : Account (I ⊕ J)) (q : Quote I J) (date : K → ℕ) (x : K → ℝ),
    0 < h → F.Pays h date (q.reverseChange ∘ v) x → (∀ t i, 1 ≤ F.rate t i) →
    (∀ k, x k ≠ 0 → ∀ j, (w j).time = (v k).time →
      -(2 * B * (w j).cost) ≤ F.rate (date k) ⬝ᵥ q.reverseChange (w j)) →
    -F.value date (q.reverseChange ∘ v) x ≤
      C * (size (F.input 0) + F.charge h) + B / 4 * ∑ k, x k * (v k).cost

/-- The positive price estimate at a precision with C ε ≤ B/4.
The extra steps are the finite family of tests. A step used at a
positive weight has to pass the tests at its own original time. -/
def Job.Positive [Fintype I] [Fintype J] (P : Job n I J) (B C : ℝ) :=
  ∀ {K : Type} [Fintype K] (v : K → Step n I J), (∀ k, P.legal (v k)) →
    ∃ (D : Type) (_ : Fintype D) (w : D → Step n I J), (∀ j, P.legal (w j)) ∧
      PriceTests v w B C

def RetentionCost : Prop :=
  ∀ {n : ℕ} {I J : Type} [Fintype I] [Fintype J] (P : Job n I J) (B C : ℝ),
    1 ≤ B → 1 ≤ C → P.Consistent → (∀ z, P.legal z → z.Bounded B) →
    Solvable P → P.Positive B C →
    ∃ (K : Type) (_ : Fintype K) (v : K → Step n I J) (x : K → ℝ), Plan P v x ∧
      motion v x n ≤ B * cost v x n ∧ B * cost v x n ≤ 10 * C * size P.request ∧
        ∀ h ≤ n, size P.start ≤ 6 * C * size (P.stock v x h)

end VASS.Linear.Timeline
