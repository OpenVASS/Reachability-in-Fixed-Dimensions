import Statements.DetectingBlock

/-! RD §3. Tag precisely the gaps that admit a smaller detecting
projection. If no entrance is tagged, every equal-rank subset
has a common floor up to the final visit. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Greedy Greedy.Marks

variable {d P : ℕ}

structure Opening (V : Space d) (T : Finset (Fin d)) (B : Thresholds)
    (τ : Kind d P) (x : Stock d) : Prop where
  smaller : τ.1 ⊂ T
  detects : Detects V τ.1
  low : mass τ.1 x ≤ B.small τ.2.1 0
  high : ∀ i ∈ T \ τ.1, B.high τ.2.1 ≤ x i

noncomputable def tags (V : Space d) (T : Finset (Fin d)) (B : Thresholds)
    (Y : View d P) : Finset (Kind d P) := by
  classical
  exact Finset.univ.filter (fun τ => Opening V T B τ Y.entry)

def DetectingMarks : Prop :=
  ∀ {d P C L : ℕ} (V : Space d) (T : Finset (Fin d)) (B : Thresholds)
    (U β : ℝ) (x : Stock d) (u : List (View d P)) (Y : View d P),
    B.Valid d C L U β → Detects V T →
    let w := u++[Y]
    Recorded x w → Ledger.Paid T x (moves (trail w)) → Ledger.Floor T x (moves (trail w)) β →
    (∀ Z ∈ w, ShortPiece T (B.high (d+1)/4) Z.item.moves) →
    Only (tags V T B) ∅ w →
    RankFloor V T x (moves (trail u)) (B.high (d+1)/4)

structure Segment (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d))
    (B : Thresholds) (U β : ℝ) (n a b : ℕ) (x : Stock d)
    (w : List (View d P)) : Prop where
  visits : Visits G A a b (trail w)
  pools : PoolsAt G A (trail w)
  blocks : LetterBlocks n (trail w)
  recorded : Recorded x w
  paid : Paid T x (moves (trail w))
  floor : Ledger.Floor T x (moves (trail w)) β
  roof : Roof T x (moves (trail w)) U
  travel : Ledger.travel T (moves (trail w)) ≤ U
  pieces : ∀ Z ∈ w, ShortPiece T (B.high (d+1)/4) Z.item.moves

structure Data (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (B : Thresholds) (U β : ℝ) (P n W c : ℕ) : Prop where
  space : cycleSpace G ≤ H
  nonempty : T.Nonempty
  prices : ∃ K, 1 ≤ K ∧ (∀ R, PhysicalRetention G A P R K) ∧
    B.Valid d (elementary c (d+supportSize d n+P+1+K)) W U β

def DetectingGroupsAt (c : ℕ) :=
  ∀ {d P n W a b : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (T : Finset (Fin d)) (x : Stock d) (B : Thresholds) (U β : ℝ)
    (τ : Kind d P) (gs hs : List (List (View d P))) (Y : View d P) (t : List (View d P))
    (Λ : Finset (GapLabel d P)),
    let V := silentSpace H A.waiting
    let us := (Y::t)::hs
    let w := gs.flatten ++ Y::(t++hs.flatten)
    Data G A H T B U β P n W c →
    Segment G A T B U β n a b x w →
    Marked (tags V T B) τ (gs++us) → Uses (gapLabel B τ) Λ (gs++us) →
    Greedy.Blocks (gapLabel B τ) Λ (T.card+2) us →
    τ.1 ⊂ T ∧ Detects V τ.1 ∧
    ∃ fs ds p, fs.length ≤ n ∧ (Y.item::ds).length ≤ supportSize d n ∧
      Replacement G A T τ.1 x a b (moves (trail w)) Y.item fs ds p

def DetectingGroups : Prop := ∃ c, DetectingGroupsAt c

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.RD
