import Statements.IntegralPrice
import Statements.ConePrices

/-! WA D.1 and D.6 for any finite set of slots within the prepared row
and term counts. The elementary coefficient does not use the original
word or stock bound M. The reference limit may be polynomial in M. -/

namespace VASS.Ordinary.Travel.Pricing.Shorten

open Matrix

variable {d : ℕ} {I J K O P : Type}

def column (t : K → Term d I J) (A : K → O → Arc d → ℤ) (i : O) (a : K) :=
  reading (A a i) (t a).query.word

noncomputable def lengths (t : K → Term d I J) (a : K) : ℝ :=
  (t a).query.word.length

noncomputable def costs [Fintype I] (t : K → Term d I J) (a : K) :=
  (t a).gain 1 (t a).query.word

noncomputable def deviations [Fintype P] (t : K → Term d I J) (U : K → P → Arc d → ℤ)
    (a : K) : ℝ := normI (fun i => column t U i a)

noncomputable def imbalance [Fintype O] [Fintype K] (A : O → K → ℤ) (x : K → ℝ) :=
  ∑ i, |Linear.evaluate (A i) x|

def Estimate [Fintype I] [Fintype K] [Fintype O] [Fintype P]
    (t : K → Term d I J) (A : K → O → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (C E : ℕ) (θ : ℝ) (x : K → ℝ) :=
  E * θ * (x ⬝ᵥ deviations t U) ≤ 2 * (E * (x ⬝ᵥ costs t) +
    θ * priceWeight C * (E * imbalance (column t A) x + x ⬝ᵥ lengths t))

def rayCount (n o L M : ℕ) := Linear.box (n+o) o (M*L+1)

def rayLimit (n o L M C E : ℕ) :=
  let r := rayCount n o L M
  let N := n*(r*M)
  let J := 1 + n*(1+(M+M*L))
  multiplier C E N J ^ limit C E * r

def RealPrice : Prop :=
  ∀ {d : ℕ} {I J K O P : Type} [Fintype K] [Fintype I] [Fintype J] [Fintype O] [Fintype P]
    (S : Setup) (t : K → Term d I J) (A : K → O → Arc d → ℤ) (U : K → P → Arc d → ℤ)
    (b θ : ℝ) (E M D R : ℕ) (x : K → ℝ),
    Rules S t A U b θ E M D R → b ≤ θ →
    rayLimit (Fintype.card K) (Fintype.card O) S.input M S.coeff E ≤ D →
    0 ≤ x → Estimate t A U S.coeff E θ x

end VASS.Ordinary.Travel.Pricing.Shorten
