import Statements.ReservedTests

/-! HR, class X. The inherited call at sum at most 2r+1 uses
one projected-rank drop and then a word at sum at most 2r.
Choose the test count constant before the local cost constant. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Outer Outer.RankSelection

namespace Reservation

def Inheritance : Prop :=
  ∀ g, ∃ e₀, ∀ e f, ∃ c₀, ∀ r c,
    3 ≤ r → e₀ ≤ e → c₀ ≤ c →
    Inherited e c (r-1) → LongAt r c f g → Inherited e c r

def WordStep : Prop :=
  ∃ g, ∀ e, ∃ f c₀, ∀ r c, 3 ≤ r → c₀ ≤ c → Inherited e c (r-1) → LongAt r c f g

end Reservation

def FromWordStep : Prop := Reservation.WordStep → ReservedWord

end VASS.Ordinary.Raw.Terminal.Redemption
