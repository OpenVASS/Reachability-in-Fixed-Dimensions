import Statements.EditPrices

/-! WA Lemma E. A stock site belongs to just one list. Lists can
share the same dates. Idle amounts are the excess of the prescribed
input over the sum of the input requirements of the priced types. -/

namespace VASS.Ordinary.Travel.Pricing.Edits

open Linear.Edit Finset

structure Flow (I : Type) where
  input : ℕ → I → ℝ
  output : ℕ → I → ℝ

variable {d h R : ℕ} {I J U : Type}

abbrev Choice (G : U → Lot d I J) (R : ℕ) := (u : U) × (G u).Removal R

def move (G : U → Lot d I J) (R : ℕ) (b : Choice G R) := b.2.move

def amount (C L M : ℕ) := power C M * M * (L+1) + 1

def count (i j C L M D : ℕ) :=
  requestBound i j (tests i j (coeff i C) D) (amount C L M)

def threshold (i C : ℕ) := 8 * coeff i C * (i+1)

def Selected (h : ℕ) (T : ℕ → Finset I) (G : U → Lot d I J) (R B : ℕ) :=
  ∃ w : List (Choice G R), w.length ≤ B ∧ Request h T (move G R) w

noncomputable def Flow.mismatch (F : Flow I) (h t : ℕ) (i : I) :=
  (if t < h then F.input t i else 0) - if t = 0 then 0 else F.output (t-1) i

noncomputable def Flow.charge [Fintype I] (F : Flow I) (h : ℕ) :=
  ∑ i, ∑ t ∈ range (h+1), |F.mismatch h t i|

variable [Fintype U]

structure Flow.Fits (F : Flow I) (h : ℕ) (T : ℕ → Finset I)
    (v : U → Item I J) (x : U → ℝ) (c : ℝ) : Prop where
  cap : 0 ≤ c
  capped : ∀ t < h, ∀ i, F.input t i ≤ c ∧ F.output t i ≤ c
  supported : ∀ t < h, ∀ i, i ∉ T t → F.input t i = 0
  enough : ∀ t < h, ∀ i, left v x t i ≤ F.input t i
  same : ∀ t < h, ∀ i, F.output t i = right v x t i + (F.input t i - left v x t i)

def EditSelection : Prop :=
  ∀ {d : ℕ} {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
    (h k L M C D : ℕ) (T : ℕ → Finset I) (G : U → Lot d I J)
    (F : Flow I) (x : U → ℝ) (c : ℝ),
    0 < h → 1 ≤ D → PricePlan d k (Fintype.card I + Fintype.card J) 0 L C →
    (∀ u, (G u).Valid h k L M T) → (∀ u, (G u).item.Limited D) → 0 ≤ x →
    F.Fits h T (fun u => (G u).item) x c →
    threshold (Fintype.card I) C *
      (F.charge h + (∑ j, |net (fun u => (G u).item) x j|) + c) <
        ∑ u, x u * (G u).item.length →
    Selected h T G (power C M) (count (Fintype.card I) (Fintype.card J) C L M D)

end VASS.Ordinary.Travel.Pricing.Edits
