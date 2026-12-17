import Statements.PricePlan
import Statements.EditRequests
import Statements.EditDual

/-! WA E.1 and the length estimate (E.4). A lot consists of a dated
return and its stock and observation rows. Empty returns with matching
input and output allow arbitrary idle stock. -/

namespace VASS.Ordinary.Travel.Pricing.Edits

open Linear.Edit Matrix

structure Lot (d : ℕ) (I J : Type) where
  query : Query d Empty
  map : I ⊕ J → Arc d → ℤ
  item : Item I J

variable {I J U : Type} {d : ℕ}

structure Lot.Valid (A : Lot d I J) (h k L M : ℕ) (T : ℕ → Finset I) : Prop where
  time : A.item.time < h
  ready : A.query.Ready L
  small : A.query.Small M
  guards : A.query.guard.card ≤ k
  limited : Limited A.query.graph A.map L
  left : 0 ≤ A.item.input
  right : 0 ≤ A.item.output
  free : ∀ i, i ∉ T A.item.time → A.item.input i = 0 ∧ A.item.output i = 0
  stock : ∀ i, A.item.output i = A.item.input i + readings A.map A.query.word (.inl i)
  obs : ∀ j, A.item.obs j = readings A.map A.query.word (.inr j)
  length : A.item.length = A.query.word.length

structure Lot.Removal (A : Lot d I J) (R : ℕ) where
  copiesUsed : ℕ
  replacement : List (Arc d)
  erased : List (Arc d)
  low : 1 ≤ copiesUsed
  high : copiesUsed ≤ R
  valid : A.query.accepts replacement
  perm : (replacement ++ erased).Perm (copies A.query.word copiesUsed)
  positive : erased ≠ []

def Lot.Removal.move {A : Lot d I J} {R : ℕ} (b : A.Removal R) : Move I J :=
  ⟨A.item.time,fun i => reading (A.map (.inl i)) b.erased,
    fun j => reading (A.map (.inr j)) b.erased⟩

def power (C M : ℕ) := pricePower C (2*C) M

def coeff (i C : ℕ) := 2*C*(i+1)

variable [Fintype I] [Fintype J]

def Lot.Resists (A : Lot d I J) (R : ℕ) (p : ℕ → I → ℝ) (z : J → ℝ) :=
  ∀ b : A.Removal R,
    p A.item.time ⬝ᵥ (fun i => (b.move.stock i : ℝ)) +
    z ⬝ᵥ (fun j => (b.move.obs j : ℝ)) ≤ -(b.erased.length:ℝ)

def EditPrices : Prop :=
  ∀ {d : ℕ} {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
    (h k L M C : ℕ) (T : ℕ → Finset I) (G : U → Lot d I J)
    (p : ℕ → I → ℝ) (z : J → ℝ),
    0 < h → PricePlan d k (Fintype.card I + Fintype.card J) 0 L C →
    (∀ u, (G u).Valid h k L M T) → Monotone p →
    (∀ t < h, ∀ i ∈ T t, p t i = p (t+1) i) →
    (∀ u, (G u).Resists (power C M) p z) →
    Paid h (coeff (Fintype.card I) C) (fun u => (G u).item)

end VASS.Ordinary.Travel.Pricing.Edits
