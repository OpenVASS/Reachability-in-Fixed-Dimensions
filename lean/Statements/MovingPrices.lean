import Statements.ConstantPrice

/-! WA C.1–C.3. The records are simultaneous changes at one time.
The local load includes supplies and drains through the absolute
discrepancy between the stock difference and the copied changes.
Only the private spaces vary between levels of price refinement. -/

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Shorten

variable {d p n L B C D E M R k l u : ℕ} {I J K O : Type}

structure Data where
  width : ℕ
  counters : ℕ
  entry : ℕ
  space : ℕ
  precision : ℕ
  size : ℕ
  power : ℕ

def Data.expense (A : Data) := A.width * (A.width * A.entry)

def Data.level (A : Data) (S : Setup) (d i j D : ℕ) :=
  S.counters = A.counters ∧
    Level S d i j A.width A.entry A.space A.precision A.size D A.power

structure Moment (d : ℕ) (I J K O : Type) where
  term : K → Term d I J
  frame : K → Frame I
  copy : K → O → I → ℤ
  weight : K → ℝ
  price : O → ℝ
  input : O → ℝ
  output : O → ℝ

variable [Fintype I] [Fintype O]

structure Moment.Valid (m : Moment d I J K O) (A : Data) (b : ℝ) : Prop where
  terms : Fintype.card I ≤ A.width
  sites : Fintype.card O ≤ A.width
  count : 0 ≤ m.weight
  left : 0 ≤ m.input
  right : 0 ≤ m.output
  copy : ∀ a, Fits 1 (m.copy a)
  spaces : ∀ a, (m.frame a).Valid A.space
  prices : ∀ a, Agree (m.term a) (m.frame a) (m.copy a) m.price
  ready : ∀ a, (m.term a).Ready A.entry A.power b
  counters : ∀ a, (m.term a).query.guard.card ≤ A.counters
  size : ∀ a, (m.term a).query.Small A.size

def Moment.permits (m : Moment d I J K O) (z : O → ℝ) :=
  ∀ a j, evaluate (applyInt (m.copy a) ((m.frame a).gen j)) z = 0

def Moment.live (m : Moment d I J K O) (s : Finset O) :=
  ∀ i ∉ s, m.input i = 0 ∧ m.output i = 0 ∧ ∀ a, m.copy a i = 0

noncomputable def Moment.move (m : Moment d I J K O) (z : O → ℝ) :=
  { m with term := fun a => { m.term a with price := (m.term a).price + fun j => evaluate (fun i => m.copy a i j) z }
           price := m.price + z }

def Moment.shift (m : Moment d I J K O) (z : O → ℝ) := { m with price := m.price + z }

def Moment.scale (m : Moment d I J K O) (r : ℝ) :=
  { m with term := fun a =>
             { m.term a with price := r • (m.term a).price, offset := r * (m.term a).offset }
           price := r • m.price }

def Moment.reverse (m : Moment d I J K O) :=
  { m with price := -m.price, input := m.output, output := m.input, copy := -m.copy }

def Moment.refine (m : Moment d I J K O) (V : K → Frame I) := {m with frame := V}

def Moment.drop [DecidableEq O] (m : Moment d I J K O) (s : Finset O) (z : O → ℝ) :=
  { m with copy := fun a i => if i ∈ s then 0 else m.copy a i
           input := fun i => if i ∈ s then 0 else m.input i
           output := fun i => if i ∈ s then 0 else m.output i
           price := fun i => if i ∈ s then z i else m.price i }

variable [Fintype K]

noncomputable def Moment.cost (m : Moment d I J K O) := ∑ a, m.weight a * costs m.term a

noncomputable def Moment.change (m : Moment d I J K O) := flow m.term m.copy m.weight

noncomputable def Moment.fault (m : Moment d I J K O) (i : O) :=
  |m.output i - m.input i - m.change i|

noncomputable def Moment.wear (m : Moment d I J K O) (E : ℕ) :=
  ∑ a, m.weight a * Pricing.wear (m.term a) (m.frame a) E

noncomputable def Moment.load (m : Moment d I J K O) (E : ℕ) := (∑ i, m.fault i) + m.wear E

def MovingPrices : Prop :=
  ∀ {d : ℕ} {I J K O : Type} [Fintype I] [Fintype K] [Fintype O]
    (m : Moment d I J K O) (A : Data) (b : ℝ), m.Valid A b →
    (∀ z r, 0 ≤ r → (∀ i, |z i| ≤ r) →
      (m.move z).Valid A (b + A.expense*r) ∧ (m.move z).cost = m.cost + z ⬝ᵥ m.change ∧
      (m.move z).load A.precision = m.load A.precision) ∧
    (∀ z, m.permits z → (m.shift z).Valid A b) ∧
    (∀ r, 0 ≤ r → (m.scale r).Valid A (r*b) ∧ (m.scale r).cost = r*m.cost) ∧
    (m.reverse.Valid A b ∧ m.reverse.cost = m.cost ∧ m.reverse.load A.precision = m.load A.precision)

end VASS.Ordinary.Travel.Pricing
