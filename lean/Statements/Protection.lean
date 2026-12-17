import Statements.Residual

/-! WA D.5. Divide the total deficit allowance among all slots in advance.
The bound on each current reserve then controls the price of conversion.
Protection quantifies over later repetitions and deletions. -/

namespace VASS.Ordinary.Travel.Pricing

variable {d : ℕ} {I J K : Type}

structure Term (d : ℕ) (I J : Type) where
  query : Query d J
  map : I → Arc d → ℤ
  price : I → ℝ
  offset : ℝ

def weight (k E : ℕ) := (k+1)*E

def ReserveBound : Prop :=
  ∀ {K : Type} [Fintype K] (E : ℕ) (T : ℝ) (e : K → ℝ), 1 ≤ E → 0 ≤ T →
    (∑ a, e a) ≤ T → (∀ a, -T ≤ weight (Fintype.card K) E * e a) →
    -T ≤ E * (∑ a, e a) ∧ ∀ a, e a ≤ 2*T

variable [Fintype I]

def Term.Ready (t : Term d I J) (L R : ℕ) (b : ℝ) :=
  t.query.Ready L ∧ Limited t.query.graph t.map L ∧
    TestFloor t.query t.map t.price t.offset b R

noncomputable def Term.gain (t : Term d I J) (m : ℕ) (w : List (Arc d)) :=
  value t.map t.price t.offset m w

noncomputable def Term.credit (t : Term d I J) (b : ℝ) (m : ℕ) (w : List (Arc d)) :=
  reserve t.map t.price t.offset b m w

def Protected (t : Term d I J) (b T : ℝ) (W D m : ℕ) (bs : List (List (Arc d))) :=
  ∀ q, 1 ≤ q → q*m ≤ D → ∀ zs : List (List (Arc d)), zs ⊆ bs →
    zs.flatten.Subperm (copies bs.flatten q) → -(q*T) ≤ W * t.credit b (q*m) zs.flatten

def Protection : Prop :=
  ∀ {d : ℕ} {I J : Type} [Fintype I] [Fintype J] (t : Term d I J)
    (b T : ℝ) (L R H W D m : ℕ) (w : List (Arc d)) (bs : List (List (Arc d))),
    t.Ready L R b → 1 ≤ m → t.query.substitute m w → Grouped t.query w L H bs →
    t.credit b m w ≤ 2*T → (∀ q, 1 ≤ q → q*m ≤ D →
      testPower d L H (q*w.length) (4*W) (q*m) ≤ R) →
    Protected t b T W D m bs

end VASS.Ordinary.Travel.Pricing
