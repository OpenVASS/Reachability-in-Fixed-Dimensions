import Statements.GroupProduct
import Statements.Reserves

/-! The price alternative on old traversals followed by grouping.
The common matrix bound M, individual generator bounds A, nominal
port errors E and affine representative bounds U remain separate. -/

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping Linear.Ordered.Family

variable {d s : ℕ}

def Grouped (W : Fin s → Journey d) (H : Space d) (r : Fin s → Representatives d)
    (f : Fin s → Row d) (A U B L V : ℕ) :=
  ∃ (C : Finset (Stock d)) (S : Finset (Fin s)),
    C.card ≤ (2*(L*V)+1)^d ∧
    Route W H r f C A U B ∧
    Groups H C (fun i => effects (W i).graph) f S ∧
    (∀ i ∈ S, GroupProduct W H r f A U B i) ∧
    ∀ k, (∃ i ∈ S, k ∈ band H f i) ∨ (W k).Shrunk H A U B

structure Layout (W : Fin s → Journey d) (H : Space d) (r : Fin s → Representatives d)
    (A U L V : ℕ) : Prop where
  small : SmallSpace H A
  size : L*V ≤ A
  positive : Grouping.Positive H
  levels : ∀ k, Levels (W k).graph H (r k) U
  entry : ∀ k, liftMark (W k).start.stock - r k (W k).start.pc ∈ H

variable {I X J T : Type} {Y : I → Type} {n c : I → ℕ}
    [Fintype I] [Fintype X] [Fintype J] [Fintype T] [∀ i, Fintype (Y i)]
    (F : Family I X J T Y d n c)

def Outcome (M : ℕ) (w : X → ℝ) (z : (i : I) → Fin (n i+1) → Stock d)
    (W : (i : I) → Fin (n i) → Journey d) (r : (i : I) → Fin (n i) → Representatives d)
    (D R : ℕ) (A U L V E : I → ℕ) :=
  let b := 2*F.extent
  let N := priceSize b (dualSize b b b M) M
  (∃ t, evaluate (F.mark t) w ≤ exteriorBound
    (Fintype.card X) (Fintype.card J) (Fintype.card T) M R) ∨
  F.Solves Finset.univ (solutionBound b M) ∨
  ∃ (i : I) (m : Fin (n i) → Fin (c i) → ℕ) (rows : Fin (n i) → Row d),
    let P := (F.part i).interval (fun k a => (m k a : ℝ)/D) (z i)
    let q := priceCap d (n i) b M R (error (L i) (V i) (E i))
    let B := N + visitBox d N (V i) (E i) q (L i)
    Report P rows N q ∧ (∀ k, Erased (W i k).graph (W i k).word (P.gain k)) ∧
    Grouped (W i) (F.part i).space (r i) rows (A i) (U i) B (L i) (V i)

def GroupedPrices : Prop :=
  ∀ {I X J T : Type} {Y : I → Type} [Fintype I] [Fintype X] [Fintype J] [Fintype T]
    [∀ i, Fintype (Y i)] {d : ℕ} {n c : I → ℕ} (F : Family I X J T Y d n c)
    (M : ℕ) (w : X → ℝ) (z : (i : I) → Fin (n i+1) → Stock d)
    (W : (i : I) → Fin (n i) → Journey d) (r : (i : I) → Fin (n i) → Representatives d)
    (D R : ℕ) (A U L V E : I → ℕ),
    F.Valid M → F.SideLists → F.Partitioned → Inventory F w z W D R L V E →
    (∀ i, Layout (W i) (F.part i).space (r i) (A i) (U i) (L i) (V i)) →
    Outcome F M w z W r D R A U L V E

end VASS.Ordinary.Journey
