import Statements.SidePayment
import Statements.PlanarAsk
import Statements.SideSign

/-! The two receiving sections incur no test in addition to the
planar request on the replacement of the initial visits. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer

variable {d P n K L a b i j h N B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {H : Space d} {D S R : Finset (Fin d)} {I : Letter d P} {C : Visit d P}
    {x y z w v : Stock d} {p q u r s t m g f : List (Stock d)}
    {cs ds es us vs bs : List (Visit d P)} {Ω : Finset (Letter d P)} {α β δ ε : ℝ}

def SideRequest : Prop :=
  ∃ c l, ∀ {d P n K L a b e : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (D S : Finset (Fin d)) (μ R : ℕ → ℕ) (p q : ℕ) (Ω : Finset (Letter d P))
    (x : Stock d) (us : List (Visit d P)) (C : Visit d P) (vs bs : List (Visit d P)) (α : ℝ),
    let U := silentSpace H A.waiting
    let fee := sideFee K (elementary l (d+L))
    let δ := ((us.length+(C::vs).length:ℕ):ℝ) * (fee*α)
    let k := Alphabet.testCost d 0 (Fintype.card (Letter d P))
    cycleSpace G ≤ H → SmallSpace H L → S ⊆ D → rankOn U S ≤ 2 →
    rankOn U S + 1 = rankOn U D → (∃ z ∈ U, Available S z) →
    (∃ w ∈ silentSpace U S, ∀ i ∈ D \ S, 0 < w i) →
    1 ≤ K → (∀ J, J ⊆ S → PhysicalRetention G A P J K) →
    VisitTest G A P μ → Monotone R → (∀ v, G.length ≤ μ v) →
    (∀ v, BoundUpdates G (μ v)) →
    (∀ v, pieces d n K (ratio c d P n K) * (4*d+2) ≤ μ v) →
    Visits G A a C.first us → Visits G A C.first b (C::vs) → Visits G A b e bs →
    us.length ≤ n → Greedy.Uses Visit.letter Ω (us++C::vs) →
    Greedy.Full Visit.letter Ω (C::vs) → Greedy.Full Visit.letter Ω bs →
    x ∈ U → Ledger.Paid D x (moves ((us++C::vs)++bs)) →
    MassCap S x (us++C::vs) α → (∀ i ∈ D \ S, δ ≤ x i) →
    RoomAt D S (x+(moves (us++C::vs)).sum) bs δ → AllRaised G A (R q) C.last →
    Alphabet.Ask G A D x a e ((us++C::vs)++bs) μ R p q k

end VASS.Ordinary.Raw.Terminal.Redemption
