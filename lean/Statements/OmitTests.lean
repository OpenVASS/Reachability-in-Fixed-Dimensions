import Statements.StockLedger

/-! Omission of stock tests in WA §6.1. The division can be made
at boundaries of simultaneous changes. An isolated change admits
omission of all tests, even after later replacements. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}

def mass (T : Finset (Fin d)) (x : Stock d) := ∑ i ∈ T, x i

def travel (T : Finset (Fin d)) (p : List (Stock d)) := mass T (expense p)

/-- A stock floor at each cut, including entry and exit. -/
def Floor (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (A : ℝ) :=
  ∀ u, u <+: p → A ≤ mass T (x+u.sum)

inductive Eases (T : Finset (Fin d)) : Stock d → List (Stock d) → ℕ → Prop
  | nil (x) : Eases T x [] 0
  | cons {x p q n R} : p ≠ [] → R ⊂ T → FreeOrder (T \ R) x p → Paid R x p →
      Eases T (x+p.sum) q n → Eases T x (p++q) (n+1)

def OmitTests : Prop :=
  (∀ {d : ℕ} (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d)) (A : ℝ) (F : ℕ),
    T.Nonempty → 0 ≤ A → Paid T x p → Floor T x p A → travel T p ≤ F*A →
    ∃ n ≤ 2*T.card*F+1, Eases T x p n) ∧
  (∀ {d : ℕ} (T R : Finset (Fin d)) (x : Stock d) (p q : List (Stock d)),
    FreeOrder (T \ R) x p → Preserves p q → Paid R x q → Paid T x q) ∧
  (∀ {d : ℕ} (T : Finset (Fin d)) (x v : Stock d), Paid T x [v] → FreeOrder T x [v])

end VASS.Linear.Ledger
