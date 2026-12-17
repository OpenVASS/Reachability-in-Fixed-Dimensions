import Statements.ReadingRules
import Statements.SideRequest

/-! Boundary estimates for a word with a uniform mass floor. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Greedy Greedy.Marks Redemption

noncomputable def openingFloor (c d L : ℕ) (A : ℝ) := A / (2*((elementary c (d+L) : ℝ)+1))

def BoundaryFloor : Prop :=
  ∃ c, ∀ {d P a b L : ℕ} (G : List (Arc d)) (C : Chunk d) (H : Space d)
    (T S : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)) (A β : ℝ),
    let U := silentSpace H C.waiting
    let B := openingFloor c d L A
    cycleSpace G ≤ H → SmallSpace H L → Visits G C a b cs → x ∈ U →
    LowFace U T S x β → Ledger.Paid T x (moves cs) → Ledger.Floor T x (moves cs) A →
    ∀ us, us <+: cs → mass S (x+(moves us).sum) ≤ B →
      ∀ i ∈ T \ S, B ≤ (x+(moves us).sum) i

def CoveredFace : Prop :=
  ∃ c l z, ∀ {d P n K L a b : ℕ} (G : List (Arc d)) (C : Chunk d)
    (H : Space d) (T S : Finset (Fin d)) (μ R : ℕ → ℕ) (p q : ℕ)
    (Ω : Finset (Letter d P)) (x : Stock d) (us : List (Visit d P))
    (W : Visit d P) (vs bs : List (Visit d P)) (A β α : ℝ),
    let U := silentSpace H C.waiting
    let B := openingFloor z d L A
    let cs := (us++W::vs)++bs
    let k := testCost d 0 (Fintype.card (Letter d P))
    cycleSpace G ≤ H → SmallSpace H L → rankOn U T ≤ 3 →
    (∃ v ∈ U, Available T v) → 1 ≤ K → (∀ J, PhysicalRetention G C P J K) →
    VisitTest G C P μ → Monotone R → (∀ v, G.length ≤ μ v) →
    (∀ v, BoundUpdates G (μ v)) →
    (∀ v, pieces d n K (ratio c d P n K) * (4*d+2) ≤ μ v) →
    Visits G C a b cs → cs.length ≤ n → Uses Visit.letter Ω (us++W::vs) →
    Greedy.Full Visit.letter Ω (W::vs) → Greedy.Full Visit.letter Ω bs →
    x ∈ U → Ledger.Paid T x (moves cs) → Ledger.Floor T x (moves cs) A → LowFace U T S x β →
    Ceiling S x cs α → 0 ≤ α → (d:ℝ)*α ≤ B →
    (n:ℝ)*(sideFee K (elementary l (d+L)) * ((d:ℝ)*α)) ≤ B →
    AllRaised G C (R q) W.last → Ask G C T x a b cs μ R p q k

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
