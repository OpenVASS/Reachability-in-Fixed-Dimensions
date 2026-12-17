import Statements.PhysicalRetention
import Statements.PaidVisits
import Statements.RangeStock

/-! Split each residual into two parts. Both are nonpositive on the
retained tests. On omitted coordinates the first part has small debits,
whereas the second part has small positive movements. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer

variable {d P n K L a b i j h N B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {H : Space d} {D S R : Finset (Fin d)} {I : Letter d P} {C : Visit d P}
    {x y z w v : Stock d} {p q u r s t m g f : List (Stock d)}
    {cs ds es us vs bs : List (Visit d P)} {Ω : Finset (Letter d P)} {α β δ ε : ℝ}

def OneSign (H : Space d) (D S : Finset (Fin d)) (B : ℕ) :=
  ∀ z ∈ H, (∀ i ∈ D \ S, -(B : ℝ) * mass S (variation z) ≤ z i) ∨
    (∀ i ∈ D \ S, z i ≤ (B : ℝ) * mass S (variation z))

def sideFee (K B : ℕ) := K + B*(K+2)

structure Split (I : Letter d P) (D S : Finset (Fin d)) (x : Stock d) (ε : ℝ)
    (p q : List (Stock d)) (z w : Stock d) : Prop where
  old : Preserves p ((q++[z])++[w])
  first : I.admits z
  second : I.admits w
  signs : ∀ i ∈ S, z i ≤ 0 ∧ w i ≤ 0
  paid : Ledger.Paid S x q
  early : ∀ i ∈ D \ S, expense q i - q.sum i + (|z i| - z i) ≤ 2*ε
  late : ∀ i ∈ D \ S, |w i| + w i ≤ 2*ε

/-- Both the selected list and the list of pooled movements with the
first residual restored are legal on the retained tests. -/
structure Pass (D S : Finset (Fin d)) (x : Stock d) (ε : ℝ)
    (cs ds : List (Visit d P)) (p q t : List (Stock d)) : Prop where
  length : ds.length = cs.length
  old : Preserves (moves cs) ((moves ds++p)++q)
  pool : Preserves (moves ds++p) t
  first : Assigned Visit.letter Letter.generates cs p
  second : Assigned Visit.letter Letter.generates cs q
  direct : Assigned Visit.letter Letter.generates cs t
  signs : ∀ i ∈ S, expense p i + p.sum i ≤ 0 ∧ expense q i + q.sum i ≤ 0
  paid : Ledger.Paid S x (moves ds)
  paidPool : Ledger.Paid S x t
  early : ∀ i ∈ D \ S, expense (moves ds++p) i - (moves ds++p).sum i ≤ 2*(cs.length*ε)
  late : ∀ i ∈ D \ S, expense q i + q.sum i ≤ 2*(cs.length*ε)

def Settles (G : List (Arc d)) (A : Chunk d) (D S : Finset (Fin d)) (x : Stock d)
    (a b : ℕ) (us vs : List (Visit d P)) :=
  ∃ ds : List (Visit d P), ∃ t, Visits G A a b ds ∧ ds.length = us.length ∧
    Ledger.Paid S x (moves ds) ∧ FreeOrder (D \ S) x (moves ds) ∧
    Assigned Visit.letter Letter.generates vs t ∧ Ledger.Paid D x (moves ds++t) ∧
    Preserves (moves (us++vs)) (moves ds++t)

/-- Room is needed only at the boundaries of the final payment section. -/
def RoomAt (D S : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (δ : ℝ) :=
  ∀ us, us <+: cs → ∀ i ∈ D \ S, δ ≤ (x+(moves us).sum) i

end VASS.Ordinary.Raw.Terminal.Redemption
