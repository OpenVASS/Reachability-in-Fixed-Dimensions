import Statements.SelectionScan
import Statements.ScanHeights

/-! One common height for a finite family, allowing a different
selection rule on each subset of the two initial waiting sets.
Only the allowance and the number of height steps multiply the
constant in the iteration count. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d r k p q a b L U B N V E X Y h n c z : ℕ} {Z : ScanTask d}
    {R : ℕ → ℕ} {A : Middle d} {I : Type} [Fintype I] {Zs : I → ScanTask d}

def ScanTask.Suitable (Z : ScanTask d) (r k : ℕ) :=
  ∀ C : Chunk d, C.waiting ⊆ Z.left ∨ C.waiting ⊆ Z.right →
    Selectable Z.space Z.active Z.interval.graph.length r k C

def SelectionBands : Prop :=
  ∀ c z, ∃ a, ∀ {I : Type} [Fintype I] {d : ℕ} (Z : I → ScanTask d) (L X n r k : ℕ),
    d ≤ L → L ≤ X → batchLength d (Fintype.card I) + 1 ≤ n →
    2 ≤ r → 1 ≤ k → (∀ i, (Z i).Valid L X) → (∀ i, (Z i).Suitable r k) →
    let N := (F r)^[a*k*n] (X+a)
    (∃ i, (Z i).Drop N) ∨
      ∃ M, elementary z X ≤ M ∧
        let s := Mixed.size L M
        let K := elementary c s
        M ≤ s ∧ s ≤ K ∧ K ≤ N ∧ ∀ i, (Z i).Full L M K N M N

def RankBands : Prop :=
  ∀ c z, ∃ a, ∀ {I : Type} [Fintype I] {d : ℕ} (Z : I → ScanTask d) (L X n r k : ℕ),
    d ≤ L → L ≤ X → batchLength d (Fintype.card I) + 1 ≤ n →
    2 ≤ r → 1 ≤ k → (∀ i, (Z i).Valid L X) →
    (∀ i, RankAllowance (dimension (Z i).space) (Z i).interval.graph.length d r k) →
    let N := (F r)^[a*k*n] (X+a)
    (∃ i, (Z i).Drop N) ∨
      ∃ M, elementary z X ≤ M ∧
        let s := Mixed.size L M
        let K := elementary c s
        M ≤ s ∧ s ≤ K ∧ K ≤ N ∧ ∀ i, (Z i).Full L M K N M N

end VASS.Ordinary.Raw.Terminal
