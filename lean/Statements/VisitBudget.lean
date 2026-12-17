import Statements.ConePrices
import Statements.RetainStock
import Statements.Upper

/-! WA (6.1). A fixed list of integral budget rows for each letter.
The two rows on each observation record its variation with either
sign of its net movement. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}

def rowBound (d P : ℕ) :=
  priceBound d ((2*columnBound d P+1)^d) (columnBound d P+1)

abbrev PriceCode (d P : ℕ) := Fin d → Fin (2*rowBound d P+1)

abbrev Fee (d P : ℕ) := PriceCode d P ⊕ Fin d ⊕ Fin d

def decode {d P : ℕ} (a : PriceCode d P) : Row d :=
  fun i => (a i).val - (rowBound d P : ℤ)

noncomputable def row (I : Letter d P) (a : PriceCode d P) : Row d := by
  classical
  exact if ∀ v, I.generates v → 0 ≤ evaluate (decode a) v then decode a else 0

noncomputable def spent (I : Letter d P) (p : List (Stock d)) : Fee d P → ℝ :=
  Sum.elim (fun a => evaluate (row I a) p.sum)
    (Sum.elim (fun i => expense p i + p.sum i) (fun i => expense p i - p.sum i))

def VisitBudget : Prop :=
  ∃ c, ∀ d P, Fintype.card (Fee d P) + rowBound d P ≤ elementary c (d+P) ∧
    ∀ I : Letter d P, (∀ a i, (row I a i).natAbs ≤ rowBound d P) ∧
      (∀ v, I.admits v → 0 ≤ spent I [v]) ∧
      (∀ p q, spent I (p++q) = spent I p + spent I q) ∧
      ∀ p q, Budget I p q ↔ spent I q ≤ spent I p

end Retain
end VASS.Ordinary.Raw.Terminal
