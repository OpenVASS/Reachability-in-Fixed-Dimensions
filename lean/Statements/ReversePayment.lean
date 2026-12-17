import Statements.PriceFilter

/-! WA B.1 and B.3. An account holds the input and output at each
time. At equal prices the boundary charges just the mismatch. Across
a price change it charges a full drain and supply, so the price can
change with zero stock. There is no idle charge. -/

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}

structure Account (I : Type) where
  input : ℕ → I → ℝ
  output : ℕ → I → ℝ
  rate : ℕ → I → ℝ

noncomputable def Account.seam (F : Account I) (t : ℕ) (i : I) :=
  if F.rate t i = F.rate (t+1) i then |F.output t i - F.input (t+1) i|
  else F.output t i + F.input (t+1) i

noncomputable def Account.charge [Fintype I] (F : Account I) (h : ℕ) :=
  ∑ t ∈ Finset.range (h-1), ∑ i, F.seam t i

structure Account.Pays [Fintype K] (F : Account I) (h : ℕ)
    (date : K → ℕ) (c : K → I → ℝ) (x : K → ℝ) : Prop where
  nonneg : 0 ≤ x
  times : ∀ k, date k < h ∨ x k = 0
  ordered : Monotone F.rate
  left : ∀ t < h, 0 ≤ F.input t
  right : ∀ t < h, 0 ≤ F.output t
  debit : ∀ t < h, ∀ i,
    (∑ k, if date k = t then x k * max (-(c k i)) 0 else 0) ≤ F.input t i
  balance : ∀ t < h, ∀ i,
    F.output t i = F.input t i + ∑ k, if date k = t then x k * c k i else 0

def Account.value [Fintype I] [Fintype K] (F : Account I)
    (date : K → ℕ) (c : K → I → ℝ) (x : K → ℝ) :=
  ∑ k, x k * (F.rate (date k) ⬝ᵥ c k)

structure Job.Consistent (P : Job n I J) : Prop where
  request : 0 ≤ P.request
  fees : ∀ z, P.legal z → 0 ≤ z.pay
  signs : ∀ t i, (∀ z, P.legal z → z.time.val = t → 0 ≤ z.change i) ∨
                 (∀ z, P.legal z → z.time.val = t → z.change i ≤ 0)

def reverseDate (h : ℕ) (z : Step n I J) := h-1-z.time.val

def through (v : K → Step n I J) (x : K → ℝ) (h : ℕ) (k : K) :=
  if (v k).time.val < h then x k else 0

noncomputable def Quote.reverseChange (q : Quote I J) (z : Step n I J) : I ⊕ J → ℝ :=
  Sum.elim (fun i => if 0 < q.rate z.time i then -z.change i else 0) z.pay

def unspent [Fintype K] (v : K → Step n I J) (x : K → ℝ) (h t : ℕ) (j : J) :=
  ∑ k, if t ≤ (v k).time.val ∧ (v k).time.val < h then x k * (v k).pay j else 0

noncomputable def Quote.carry [Fintype K] (q : Quote I J)
    (P : Job n I J) (v : K → Step n I J) (x : K → ℝ) (h t r : ℕ) : I ⊕ J → ℝ :=
  Sum.elim (fun i => if 0 < q.rate t i then P.stock v x r i else 0) (unspent v x h r)

noncomputable def Quote.back [Fintype K] (q : Quote I J)
    (P : Job n I J) (v : K → Step n I J) (x : K → ℝ) (h : ℕ) : Account (I ⊕ J) where
  input t := q.carry P v x h (h-1-t) (h-t)
  output t := q.carry P v x h (h-1-t) (h-1-t)
  rate t := Sum.elim (fun i => max 1 (q.rate (h-1-t) i)) q.fee

def ReversePayment : Prop :=
  ∀ {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (P : Job n I J)
    (v : K → Step n I J) (x : K → ℝ) (q : Quote I J) (h : ℕ),
    P.Consistent → Plan P v x → h ≤ n →
    let F := q.back P v x h
    let dates := reverseDate h ∘ v
    let changes := q.reverseChange ∘ v
    F.Pays h dates changes (through v x h) ∧ (∀ t i, 1 ≤ F.rate t i) ∧
      (∑ i, F.input 0 i) = q.active P v x h ∧ F.charge h ≤ 2 * q.jumps P v x ∧
      (∀ z : Step n I J, z.time.val < h →
        F.rate (reverseDate h z) ⬝ᵥ q.reverseChange z = -q.profit z) ∧
      F.value dates changes (through v x h) = -q.revenue v x h ∧
      (∑ k, through v x h k * (v k).cost) = cost v x h

end VASS.Linear.Timeline
