import Statements.Nominal
import Statements.PriceVisit

/-!
OP §3 on old visits. A visit has an actual run, not a prescribed
cycle inventory. Both endpoint discrepancies include the allowance
for fixed bridges.
-/

namespace VASS.Ordinary
open Linear Linear.Ordered
open Linear.Ordered.Family

structure Journey (d : ℕ) where
  graph : List (Arc d)
  word : List (Arc d)
  start : Config d
  finish : Config d

namespace Journey

variable {d c : ℕ} (W : Journey d)

structure Old (A : Fin c → Row d) (a b : Stock d) (D L V E : ℕ) : Prop where
  run : Run W.graph W.start W.word W.finish
  cover : CoversCycles W.graph A D
  length : W.graph.length ≤ L
  updates : ∀ e ∈ W.graph, ∀ j, (e.change j).natAbs ≤ V
  entry : ∀ j, |(W.start.stock j : ℝ) - a j| ≤ E
  exit : ∀ j, |(W.finish.stock j : ℝ) - b j| ≤ E

/-- Projection recovers the old word exactly. The same proper
subspace works in every restriction of this visit's product. -/
structure Stored (H : Submodule ℝ (Stock d)) (f : Row d) (B : ℕ) : Prop where
  sign : CycleNonnegative W.graph f
  box : Store.InBox W.graph f B W.start W.word
  lift : ∃ u, Run (Store.product W.graph f B)
      (Store.liftConfig f B W.start) u (Store.liftConfig f B W.finish) ∧
    u.map (Store.project B) = W.word
  drop : ∃ K : Submodule ℝ (Stock d), K < H ∧
    (∀ v ∈ K, evaluate f v = 0) ∧
    ∀ G, G ⊆ Store.product W.graph f B →
      ∀ p u, Walk G p u p → liftRow (effect u) ∈ K

def error (L V E : ℕ) := E + L*V + E

def priceCap (d s D M R E : ℕ) :=
  readingFactor d s D M * (R+3*E) + d*priceSize D (dualSize D D D M) M * E

variable {I X J T : Type} {U : I → Type} {s c : I → ℕ} [Fintype X]
    (F : Family I X J T U d s c)

structure Inventory (w : X → ℝ) (z : (i : I) → Fin (s i+1) → Stock d)
    (W : (i : I) → Fin (s i) → Journey d) (D R : ℕ) (L V E : I → ℕ) : Prop where
  positive : 0 < D
  inputs : ∀ x, 0 ≤ w x
  equations : ∀ j, |evaluate (F.L j) w| ≤ R
  marks : ∀ t, 0 ≤ evaluate (F.mark t) w
  sides : ∀ i t, -(E i : ℝ) ≤ evaluate ((F.part i).O t) w
  visits : ∀ i, 0 < s i
  start : ∀ i, z i 0 = Visits.project (F.part i).left w
  finish : ∀ i, z i (Fin.last (s i)) = Visits.project (F.part i).right w
  internal : ∀ i k, k ≠ 0 → k ≠ Fin.last (s i) → ∀ j, 0 ≤ z i k j
  old : ∀ i k, (W i k).Old ((F.part i).column k) (z i k.castSucc) (z i k.succ)
    D (L i) (V i) (E i)

variable [Fintype I] [Fintype J] [Fintype T] [∀ i, Fintype (U i)]

def Reduction (M : ℕ) (w : X → ℝ) (z : (i : I) → Fin (s i+1) → Stock d)
    (W : (i : I) → Fin (s i) → Journey d) (D R : ℕ) (L V E : I → ℕ) :=
  let A := 2*F.extent
  let N := priceSize A (dualSize A A A M) M
  (∃ t, evaluate (F.mark t) w ≤ exteriorBound
    (Fintype.card X) (Fintype.card J) (Fintype.card T) M R) ∨
  F.Solves Finset.univ (solutionBound A M) ∨
  ∃ (i : I) (m : Fin (s i) → Fin (c i) → ℕ) (rows : Fin (s i) → Row d),
    let P := (F.part i).interval (fun k a => (m k a : ℝ)/D) (z i)
    let q := priceCap d (s i) A M R (error (L i) (V i) (E i))
    Report P rows N q ∧ ∀ k,
      Erased (W i k).graph (W i k).word (P.gain k) ∧
      (W i k).Stored (F.part i).space (rows k)
        (visitBox d N (V i) (E i) q (W i k).graph.length)

def WalkPrices : Prop :=
  ∀ {I X J T : Type} {U : I → Type} [Fintype I] [Fintype X] [Fintype J] [Fintype T]
    [∀ i, Fintype (U i)] {d : ℕ} {s c : I → ℕ} (F : Family I X J T U d s c)
    (M : ℕ) (w : X → ℝ) (z : (i : I) → Fin (s i+1) → Stock d)
    (W : (i : I) → Fin (s i) → Journey d) (D R : ℕ) (L V E : I → ℕ),
    F.Valid M → F.Initialize → F.Partitioned → Inventory F w z W D R L V E →
    Reduction F M w z W D R L V E

end Journey
end VASS.Ordinary
