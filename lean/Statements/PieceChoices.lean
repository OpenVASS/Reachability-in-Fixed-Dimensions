import Statements.PieceWords
import Statements.LocalGap

/-! Recombining disjoint intervals in HR §§3.1–3.2.
Each nonempty piece uses 1/(N+1) of the outside permission.
The peak tests and the numbers of sites add. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def PieceRule (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (α U : ℝ)
    (a b L N c j k : ℕ) (μ R : ℕ → ℕ) :=
  ∀ {i l : ℕ} {y : Stock d} {q : List (Stock d)},
    a ≤ i → i ≤ l → l ≤ b → AtCuts G A i (l+1) q →
    Z.Ready G A V T y i l q L → Ledger.Paid T y q →
    mass T y ≤ U → travel T q ≤ U →
    (RankFloor V T y q α ∨ ∃ S ⊂ T, FreeOrder (T \ S) y q) →
    (Z.part (1/(N+1:ℝ))).Choice G A V T y i l q c j μ R k 1

def PieceChoices : Prop :=
  ∀ {d a b L N c j k n : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (p : List (Stock d))
    (α U : ℝ) (μ R : ℕ → ℕ),
    let V := silentSpace H A.waiting
    cycleSpace G ≤ H → a ≤ b → AtCuts G A a (b+1) p →
    Z.Ready G A V T x a b p L → Ledger.Paid T x p → Roof T x p U → travel T p ≤ U →
    Pieces V T α x p n → n ≤ N+1 → Monotone μ → Monotone R →
    PieceRule G A V Z T α U a b L N c j k μ R →
    Z.Choice G A V T x a b p c j μ R (n*k) n

/-- The inductive call on at most o tests, with fixed local
data and a common allowance μ for each child. -/
def RenewalAt (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (P D X r c o k : ℕ) (μ R : ℕ → ℕ) :=
  ∀ {a b : ℕ} {Z : Reservation d} {T : Finset (Fin d)} {x : Stock d}
    {cs : List (Visit d P)},
    Scene G A H X → Entry G A H Z P D X a b →
    let V := silentSpace H A.waiting
    T.card ≤ o → rankOn H A.waiting + rankOn V T ≤ 2*r →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ X+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) X →
    Z.Choice G A V T x a b (moves cs) c (r-1) μ R k 1

def PieceCalls : Prop :=
  ∀ {d P D a b L N X r c f g u s w k o n : ℕ} (G : List (Arc d)) (A : Chunk d)
    (H : Space d) (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (α U : ℝ) (μ R : ℕ → ℕ),
    let V := silentSpace H A.waiting
    Scene G A H L → Entry G A H Z P D L a b →
    T.card ≤ o+1 → 2 ≤ rankOn V T → rankOn H A.waiting + rankOn V T ≤ 2*r →
    a ≤ b → Compatible Z G A P L a (b+1) → AtCuts G A a (b+1) p →
    Z.Ready G A V T x a b p L → Ledger.Paid T x p → Roof T x p U → travel T p ≤ U →
    Pieces V T α x p n → n ≤ N+1 → (L+1)*(N+1) ≤ X →
    0 < α → U ≤ selectionCost w 3 1 X * α →
    FloorAt r c f g w → LongAt After r c u s →
    RenewalAt G A H P D X r c o k μ R →
    elementary g (d+P+Z.width) ≤ k → elementary s (d+P) ≤ k →
    (∀ h, selectionCost f 3 1 (X+h) ≤ μ h) →
    (∀ h, selectionCost u 3 1 (X+h) ≤ μ h) →
    Monotone μ → Monotone R → Z.Choice G A V T x a b p c (r-1) μ R (n*k) n

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
