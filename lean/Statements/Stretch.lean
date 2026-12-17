import Statements.Panel

/-! Linear descriptions for consecutive rank-three and lower
visits with fixed bridges between them. Zero period fixes the
port exactly, including at the two outer ends of the chain. -/

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear

variable {d : ℕ}

def LowData (M R N : ℕ) : Chain d → Prop
  | .visit J => ∃ A : Model d, A.Ports J M R N
  | .bridge x y => ∀ i, ((y i : ℤ) - x i).natAbs ≤ 2^(R+M)
  | .join r s => r.last = s.first ∧ LowData M R N r ∧ LowData M R N s

def Period (M R D : ℕ) (x : Stocking d) :=
  D ≤ 2^M ∧ (D = 0 → Bounded (2^(R+M)) x)

structure Stretch (s : Chain d) (M R N D E : ℕ) (A : Model d) : Prop where
  cols : Fintype.card A.X ≤ 5*M*s.size + 2*d
  rows : Fintype.card A.R ≤ 5*M*s.size + 2*d
  coeff : Fits (2^M) A.row
  rhs : SmallReadings (2^(R+(2*M+2))) A.row A.old
  first : A.input A.old = s.first
  last : A.output A.old = s.last
  restore : ∀ v, A.Same v → Bounded (portLimit R) v →
    Panel.Allows M D s.first (A.input v) ∧ Panel.Allows M E s.last (A.output v) ∧
    s.Exec (A.input v) (A.output v) (N*s.size)

def StretchRule : Prop :=
  ∀ {d : ℕ} (s : Chain d) (M R N D E : ℕ),
    d ≤ M → 0 < N → LowData M R N s → Period M R D s.first → Period M R E s.last →
    ∃ A, Stretch s M R N D E A

end VASS.Ordinary.Raw.Terminal
