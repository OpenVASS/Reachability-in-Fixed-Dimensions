import Statements.TimedPrices

/-! WA B.3. The price of a stock is zero where its changes are
not copied, and at least one wherever they are copied. The original
chronological order is used here, so prices decrease. The scalar B
is the reciprocal of the paper's α and the dual error is δ². -/

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}

structure Quote (I J : Type) where
  rate : ℕ → I → ℝ
  fee : J → ℝ
  decreasing : Antitone rate
  high : ∀ t i, rate t i = 0 ∨ 1 ≤ rate t i
  fee_high : ∀ j, 1 ≤ fee j

def Step.Bounded [Fintype I] [Fintype J] (z : Step n I J) (B : ℝ) :=
  0 ≤ z.cost ∧ 8 * ((∑ i, |z.change i|) + ∑ j, |z.pay j|) ≤ B * z.cost

def Quote.profit [Fintype I] [Fintype J] (q : Quote I J) (z : Step n I J) :=
  q.rate z.time ⬝ᵥ z.change - q.fee ⬝ᵥ z.pay

def Quote.revenue [Fintype I] [Fintype J] [Fintype K] (q : Quote I J)
    (v : K → Step n I J) (x : K → ℝ) (h : ℕ) :=
  ∑ k, if (v k).time.val < h then x k * q.profit (v k) else 0

noncomputable def Quote.jumps [Fintype I] [Fintype K] (q : Quote I J)
    (P : Job n I J) (v : K → Step n I J) (x : K → ℝ) :=
  ∑ k : Fin (n+1), ∑ i, if 0 < k.val ∧ k.val < n ∧ q.rate k i < q.rate (k.val-1) i
    then P.stock v x k i else 0

noncomputable def Quote.active [Fintype I] [Fintype K] (q : Quote I J)
    (P : Job n I J) (v : K → Step n I J) (x : K → ℝ) (h : ℕ) :=
  ∑ i, if 0 < q.rate (h-1) i then P.stock v x h i else 0

def PriceFilter : Prop :=
  ∀ {n : ℕ} {I J : Type} [Fintype I] [Fintype J] (P : Job n I J) (B δ : ℝ),
    1 ≤ B → 0 < δ → B * ((n:ℝ)+1) * δ ≤ 1 → (0 ≤ P.request) →
    (∀ z, P.legal z → z.Bounded B) → Solvable P →
    ∃ (K : Type) (_ : Fintype K) (v : K → Step n I J) (x : K → ℝ), Plan P v x ∧
      ∀ {D : Type} [Fintype D] (w : D → Step n I J), (∀ j, P.legal (w j)) →
        ∃ q : Quote I J,
          (∀ k, q.profit (v k) ≤ 2 * B * (v k).cost) ∧
          (∀ j, q.profit (w j) ≤ 2 * B * (w j).cost) ∧
          q.jumps P v x ≤ δ ∧ q.active P v x n ≤ (∑ i, P.request i) + B * δ^2 ∧
          ∀ h, 3 * B / 4 * cost v x h ≤ q.revenue v x h + B * δ^2

end VASS.Linear.Timeline
