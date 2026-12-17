import Statements.OrderedRecords

/-! WA E.3. All lists may share the time axis, with separate stock
coordinates. The offset is minus the running allowance B*. The final
weighted inequality only uses the orders and the uniform box. -/

namespace VASS.Linear.Edit

open Finset Matrix

structure Item (I J : Type) where
  time : ℕ
  input : I → ℝ
  output : I → ℝ
  obs : J → ℝ
  length : ℝ

structure Rates (I J : Type) where
  cut : ℕ → I → ℝ
  offset : ℕ → I → ℝ
  extra : J → ℝ

variable {I J U : Type}

structure Rates.Box (p : Rates I J) (T : ℕ → Finset I) (K : ℕ) : Prop where
  cut : ∀ t i, |p.cut t i| ≤ 2*K
  offset : ∀ t i, |p.offset t i| ≤ 2*K
  extra : ∀ j, |p.extra j| ≤ 2*K
  order : ∀ t, ∀ i ∈ T t, p.cut (t+1) i ≤ p.cut t i
  decreasing : Antitone p.offset

variable [Fintype I] [Fintype J]

structure Item.Limited (e : Item I J) (D : ℕ) : Prop where
  left : 0 ≤ e.input
  right : 0 ≤ e.output
  nonneg : 0 ≤ e.length
  bound : (∑ i, (e.input i + e.output i)) + ∑ j, |e.obs j| ≤ D * e.length

noncomputable def reward (x y b : I → ℝ) (z : J → ℝ) (e : Item I J) : ℝ :=
  (x-b) ⬝ᵥ e.input - (y-b) ⬝ᵥ e.output - z ⬝ᵥ e.obs

noncomputable def Rates.value (p : Rates I J) (e : Item I J) :=
  reward (p.cut e.time) (p.cut (e.time+1)) (p.offset e.time) p.extra e

def scale (K D : ℕ) := 4*K*(16*D)

def period (i K D : ℕ) := (3*i+1)*8*(1+4*K*D)

def tests (i j K D : ℕ) :=
  (scale K D+1)^j * Records.size (scale K D) (period i K D) (3*i)

def EditGrid : Prop :=
  ∀ {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
    (h K D : ℕ) (T : ℕ → Finset I) (v : U → Item I J) (m : U → ℝ),
    1 ≤ D → (∀ u, (v u).time < h) → (∀ u, (v u).Limited D) → 0 ≤ m →
    (∀ s ⊆ range h, s.card ≤ tests (Fintype.card I) (Fintype.card J) K D →
      ∃ p : Rates I J, p.Box T K ∧ ∀ u, (v u).time ∈ s → (v u).length ≤ p.value (v u)) →
    ∃ p : Rates I J, p.Box T K ∧
      (∑ u, m u * (v u).length) ≤ 2 * ∑ u, m u * p.value (v u)

end VASS.Linear.Edit
