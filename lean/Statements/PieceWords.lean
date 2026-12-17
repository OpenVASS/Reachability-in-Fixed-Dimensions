import Statements.OutsidePayment

/-! HR §3. Divide a word into pieces. On each piece either
all full-rank subsets retain a common stock floor or some test
can be omitted, protected by the whole variation. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

inductive Pieces (V : Space d) (T : Finset (Fin d)) (α : ℝ) :
    Stock d → List (Stock d) → ℕ → Prop
  | nil (x) : Pieces V T α x [] 0
  | cons {x p q n} : p ≠ [] →
      (RankFloor V T x p α ∨ ∃ R ⊂ T, FreeOrder (T \ R) x p) →
      Pieces V T α (x+p.sum) q n → Pieces V T α x (p++q) (n+1)

def LowPieces : Prop :=
  ∀ {d K : ℕ} (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (p : List (Stock d)) (α β : ℝ),
    T.Nonempty → 0 ≤ β → Ledger.Paid T x p → Ledger.Floor T x p β → travel T p ≤ K*β →
    ∃ n ≤ 2*T.card*K+1, Pieces V T α x p n

def Compatible (Z : Reservation d) (G : List (Arc d)) (A : Chunk d) (P L a b : ℕ) :=
  ∃ cs : List (Visit d P), Visits G A a b cs ∧ PoolsAt G A cs ∧
    Subcones Z.cone cs ∧ cs.length ≤ L+1

def CutWords : Prop :=
  ∀ {d P L a b : ℕ} (G : List (Arc d)) (A : Chunk d) (Z : Reservation d)
    (cs : List (Visit d P)),
    Run G A.start A.word A.finish → Visits G A a b cs → PoolsAt G A cs →
    Subcones Z.cone cs → cs.length ≤ L+1 →
    Compatible Z G A P L a b ∧
    ∃ p, Coarsens (moves cs) p ∧ AtCuts G A a b p ∧
      ∀ {i j : ℕ} {q : List (Stock d)}, a ≤ i → i ≤ j → j < b → AtCuts G A i (j+1) q →
      ∃ ds : List (Visit d P), Visits G A i (j+1) ds ∧ PoolsAt G A ds ∧
        Subcones Z.cone ds ∧ ds.length ≤ L+1 ∧ moves ds = q

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
