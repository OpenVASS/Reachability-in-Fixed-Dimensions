import Statements.InternalReturn

/-! Output needed from the two optimizations of HR §§3.1–3.2.
N counts recursive pieces and depends on the entering data.
W also accounts for the number of visits, the reciprocal of the
remaining budget and the incoming variation bound. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer
open Outer.Alphabet Outer.RankSelection

variable {d : ℕ}

def Optimized {P : ℕ} (G : List (Arc d)) (A : Chunk d)
    (Z : Reservation d) (V : Space d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (a b N W : ℕ) :=
  ∃ (us : List (Visit d P)) (p q : List (Stock d)) (α : ℝ) (n : ℕ),
    Changes T cs us p ∧ Budget Z.cone (moves cs) (moves us) ∧
    Revision Z V T (moves us) q ((1-(1/2:ℝ))*Z.limit*Z.credit) ∧
    AtCuts G A a (b+1) q ∧ Ledger.Paid T x q ∧
    Pieces V T α x q n ∧ n ≤ N+1 ∧ 0 < α ∧ Roof T x q (W * α) ∧ travel T q ≤ W * α

def OptimizeAt (g w v : ℕ) :=
  ∀ {d D L a b P : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d) (cs : List (Visit d P)),
    Scene G A H L → Entry G A H Z P D L a b →
    let V := silentSpace H A.waiting
    2 ≤ rankOn V T →
    a ≤ b → Visits G A a (b+1) cs → PoolsAt G A cs → Subcones Z.cone cs →
    cs.length ≤ L+1 → Ledger.Paid T x (moves cs) → Z.Ready G A V T x a b (moves cs) L →
    let β := gap V T x
    0 < β → Roof T x (moves cs) (selectionCost w 3 1 L * β) →
    travel T (moves cs) ≤ selectionCost w 3 1 L * β →
    Optimized G A Z V T x cs a b (selectionCost g 3 1 D) (selectionCost v 3 1 L)

def Optimization : Prop := ∃ g, ∀ w, ∃ v, OptimizeAt g w v

def OptimizedCalls : Prop :=
  ∀ {d P D a b L N X r c f g u s w k o W : ℕ} (G : List (Arc d)) (A : Chunk d)
    (H : Space d) (Z : Reservation d) (T : Finset (Fin d)) (x : Stock d)
    (cs : List (Visit d P)) (μ R : ℕ → ℕ),
    let V := silentSpace H A.waiting
    Scene G A H L → Entry G A H Z P D L a b →
    T.card ≤ o+1 → 2 ≤ rankOn V T → rankOn H A.waiting + rankOn V T ≤ 2*r →
    a ≤ b → Compatible Z G A P L a (b+1) →
    Z.Ready G A V T x a b (moves cs) L → Optimized G A Z V T x cs a b N W →
    ((L+1)*2+1)*(N+1) ≤ X → W ≤ selectionCost w 3 1 X →
    FloorAt r c f g w → LongAt After r c u s →
    RenewalAt G A H P D X r c o k μ R →
    elementary g (d+P+Z.width) ≤ k → elementary s (d+P) ≤ k →
    (∀ h, selectionCost f 3 1 (X+h) ≤ μ h) →
    (∀ h, selectionCost u 3 1 (X+h) ≤ μ h) →
    Monotone μ → Monotone R →
    ∃ us p, Changes T cs us p ∧
      Z.Choice G A V T x a b (moves us) c (r-1) μ R ((N+1)*k) (N+1)

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
