import Statements.CreditRates

/-! The input to a trial consists of a word with its recorded
stocks, the unscaled permission, and the current assignment of
sponsors. Only the last field changes on a successful prefix. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer Outer.Alphabet
open Greedy Greedy.Marks

variable {d P : ℕ}

structure Region (G : List (Arc d)) (A : Chunk d) (V : Space d) (Z : Reservation d)
    (T : Finset (Fin d)) (x : Stock d) (B : Thresholds) (U : ℝ) (n J : ℕ)
    (D : Finset (Kind d P)) (funds : List (Sponsor d P)) (a b : ℕ) (y : Stock d)
    (w : List (View d P)) : Prop where
  shift : y-x ∈ V
  visits : Visits G A a b (trail w)
  pools : PoolsAt G A (trail w)
  blocks : LetterBlocks n (trail w)
  length : w.length ≤ J
  cones : Subcones Z.cone (trail w)
  recorded : Recorded y w
  ready : Z.Ready G A V T y a (b-1) (moves (trail w)) J
  paid : Paid T y (moves (trail w))
  travel : Ledger.travel Finset.univ (moves (trail w)) ≤ U
  roof : Roof T y (moves (trail w)) U
  covered : Covered V T x B D funds (fraction J) (creditSize J) w

structure SupportData (G : List (Arc d)) (A : Chunk d) (H : Space d) (Z : Reservation d)
    (T : Finset (Fin d)) (B : Thresholds) (U : ℝ) (P n J N c : ℕ) : Prop where
  space : cycleSpace G ≤ H
  nonempty : T.Nonempty
  rows : rowBound d Z.width ≤ rowBound d P
  parts : N ≤ J
  size : supportSize d n ≤ J
  prices : ∃ K W H₀,
    let C := elementary c (d+supportSize d n+P+Z.width+K)
    1 ≤ K ∧ (∀ R, PhysicalRetention G A P R K) ∧
    1 ≤ C ∧ C ≤ J ∧ W ≤ J ∧ B.Valid d C W U H₀

open scoped Classical in
def MarkedSupportAt (c : ℕ) :=
  ∀ {d P n J N a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x y : Stock d) (B : Thresholds) (U : ℝ)
    (D : Finset (Kind d P)) (funds : List (Sponsor d P)) (τ : Kind d P)
    (gs hs : List (List (View d P))) (Y : View d P) (t : List (View d P))
    (Λ : Finset (GapLabel d P)),
    let V := silentSpace H A.waiting
    let Z' := Z.part (1/((N:ℝ)+1))
    let us := (Y::t)::hs
    let w := gs.flatten ++ Y::(t++hs.flatten)
    let M := B.high τ.2.1
    SupportData G A H Z T B U P n J N c →
    Region G A V Z T x B U n J D funds a b y w →
    Marked (active V T x B D) τ (gs++us) → Uses (gapLabel B τ) Λ (gs++us) →
    Greedy.Blocks (gapLabel B τ) Λ (T.card+2) us →
    τ ∈ D ∧ rankOn V τ.1 + 1 = rankOn V T ∧
    ∃ β qs fs ds, ∃ E : Sponsor d P, 0 ≤ β ∧ β ≤ fraction J ∧
      E.visit = Y.item ∧ (∀ i ∈ τ.1, E.cap i = 0) ∧ (∀ i ∈ T \ τ.1, E.cap i ≤ β*M) ∧
      Region G A V Z T x B U n J (D.erase τ) (E::funds) a Y.item.first y gs.flatten ∧
      moves qs = moves (trail gs.flatten) ∧ moves (qs++Y.item::ds) = moves (trail w) ∧
      fs.length ≤ n ∧ (Y.item::ds).length ≤ supportSize d n ∧
      Visits G A Y.item.first b (Y.item::ds) ∧
      Protection G A V Z' T τ.1 a Y.item.first y qs fs Y.item ds β M

def MarkedSupport : Prop := ∃ c, MarkedSupportAt c

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
