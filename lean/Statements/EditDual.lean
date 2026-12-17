import Statements.EditGrid

/-! WA E.2–E.3. The maximum is a common cap for all stocks.
The charge includes both outer boundaries. Idles are actual columns
of the length inequality and therefore cost zero length. -/

namespace VASS.Linear.Edit

open Finset

variable {I J U : Type}

noncomputable def idle (J : Type) (t : ℕ) (i : I) : Item I J := by
  classical
  exact ⟨t,Pi.single i 1,Pi.single i 1,0,0⟩

def Idles (h : ℕ) (T : ℕ → Finset I) (v : U → Item I J) :=
  ∀ t < h, ∀ i ∈ T t, ∃ u, v u = idle J t i

variable [Fintype U]

noncomputable def left (v : U → Item I J) (m : U → ℝ) (t : ℕ) (i : I) :=
  ∑ u, if (v u).time = t then m u * (v u).input i else 0

noncomputable def right (v : U → Item I J) (m : U → ℝ) (t : ℕ) (i : I) :=
  ∑ u, if (v u).time = t then m u * (v u).output i else 0

noncomputable def seam (v : U → Item I J) (m : U → ℝ) (t : ℕ) (i : I) :=
  left v m t i - if t = 0 then 0 else right v m (t-1) i

noncomputable def net (v : U → Item I J) (m : U → ℝ) (j : J) :=
  ∑ u, m u * (v u).obs j

def Capped (h : ℕ) (v : U → Item I J) (m : U → ℝ) (c : ℝ) :=
  ∀ t < h, ∀ i, left v m t i ≤ c ∧ right v m t i ≤ c

variable [Fintype I] [Fintype J]

noncomputable def charge (h : ℕ) (v : U → Item I J) (m : U → ℝ) :=
  (∑ i, ∑ t ∈ range (h+1), |seam v m t i|) + ∑ j, |net v m j|

def Paid (h K : ℕ) (v : U → Item I J) :=
  ∀ m : U → ℝ, 0 ≤ m → ∀ c, 0 ≤ c → Capped h v m c →
    (∑ u, m u * (v u).length) ≤ K * (charge h v m + c)

def EditDual : Prop :=
  ∀ {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
    (h K : ℕ) (T : ℕ → Finset I) (v : U → Item I J),
    (∀ u, (v u).time < h) →
    (Idles h T v → Paid h K v →
      ∃ p : Rates I J, p.Box T K ∧ ∀ u, (v u).length ≤ p.value (v u)) ∧
    (∀ p : Rates I J, p.Box T K → ∀ m : U → ℝ,
      ∀ c, 0 ≤ c → Capped h v m c →
        (∑ u, m u * p.value (v u)) ≤
          (4*K)*(charge h v m + Fintype.card I * c))

end VASS.Linear.Edit
