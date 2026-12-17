import Statements.VisitRule

/-! Simultaneous terminal calculation for single-visit descriptions.
Controls are local to each visit. A bridge between visits has one
fixed physical displacement. At concatenation the stock vectors must
match in every coordinate. -/

namespace VASS.Ordinary.Raw

inductive Chain (d : ℕ)
  | visit (J : Journey d)
  | bridge (x y : Stocking d)
  | join (s t : Chain d)

namespace Chain

variable {d : ℕ}

def first : Chain d → Stocking d
  | visit J => J.start.stock
  | bridge x _ => x
  | join s _ => s.first

def last : Chain d → Stocking d
  | visit J => J.finish.stock
  | bridge _ y => y
  | join _ t => t.last

def size : Chain d → ℕ
  | visit _ | bridge .. => 1
  | join s t => s.size + t.size

def Exec : Chain d → Stocking d → Stocking d → ℕ → Prop
  | visit J, x, y, k => Connects J x y k
  | bridge a b, x, y, k => 1 ≤ k ∧ ∀ i, (y i : ℤ) - x i = (b i : ℤ) - a i
  | join s t, x, y, k => ∃ z m n, s.Exec x z m ∧ t.Exec z y n ∧ m+n ≤ k

def Admits (B T : ℕ) : Chain d → Prop
  | visit J => ∃ P, Sheet.Describes P J B T
  | bridge a b => ∀ i, ((b i : ℤ) - a i).natAbs ≤ B
  | join s t => s.last = t.first ∧ Admits B T s ∧ Admits B T t

def Closed (s : Chain d) (k : ℕ) := s.Exec s.first s.last k

/-- A threshold and length computable before looking at the
designation. Only outside stocks are bounded on input. -/
def Joint : Prop :=
  ∃ c, ∀ {d : ℕ} (B : ℕ) (s : Chain d),
    0 < B → d ≤ B → s.size ≤ B → Linear.Bounded B s.first → Linear.Bounded B s.last →
    Admits B (elementary c B) s → s.Closed (elementary c B)

end Chain
end VASS.Ordinary.Raw
