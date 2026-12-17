import Statements.SparseGain
import Proofs.Upper.Gains.Small
import Proofs.Upper.Minors.Sparse
import Proofs.Upper.Dual.Small
import Proofs.Upper.Lattice.Space

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J] {M δ : ℕ} {A : J → I → ℤ}

theorem sparse_inequalities (hA : MinorBound A δ) (f : I → ℕ)
    (h : ∀ j, 0 ≤ read (A j) f) (i : I) (hi : 0 < f i) :
    ∃ g : I → ℕ, (∀ j, 0 ≤ read (A j) g) ∧ 0 < g i ∧
      Bounded δ g ∧ (support g).card ≤ Fintype.card J + 1 := by
  classical
  let x : I ⊕ J → ℕ := Sum.elim f fun j => (read (A j) f).toNat
  have hx : Kernel (slacks A) x := by
    intro j
    rw [read_slacks]
    change read (A j) f - ((read (A j) f).toNat : ℤ) = 0
    rw [Int.toNat_of_nonneg (h j),sub_self]
  obtain ⟨v,hv,hp,_,hb,hs⟩ := sparse_hit _ _ x (.inl i) hA.slacks hx hi
  refine ⟨fun j => v (.inl j),fun j => ?_,hp,fun i => hb _,?_⟩
  · have he := hv j
    rw [read_slacks,sub_eq_zero] at he
    rw [he];exact Int.natCast_nonneg _
  · refine le_trans ?_ (show (support v).card ≤ _ from hs)
    exact Finset.card_le_card_of_injOn Sum.inl (by intro i hi;simpa using hi)
      (fun _ _ _ _ he => Sum.inl.inj he)

theorem obstruction_bound {y : I → ℕ} (hy : Obstructs A y) (h : Fits M A) :
    ∃ u, Obstructs A u ∧ Bounded (minorSize (Fintype.card I) M) u := by
  let B : J → I → ℤ := fun j i => -A j i
  have eh (j) (x : I → ℕ) : read (B j) x = -read (A j) x := by
    simp [B,read,Finset.sum_neg_distrib]
  have hm : MinorBound B (minorSize (Fintype.card I) M) := by
    have hb := entry_minors (fun i j => B j i) M (fun i j => by simpa [B] using h j i)
    intro n r c
    rw [← Matrix.det_transpose]
    exact hb n c r
  obtain ⟨i,hi⟩ := hy.1
  obtain ⟨v,hv,hp,hb,_⟩ := sparse_inequalities hm y (fun j =>
    (eh j y).symm ▸ neg_nonneg.mpr (hy.2 j)) i hi
  exact ⟨v,⟨⟨i,hp⟩,fun j => neg_nonneg.mp ((hv j).trans (eh j v).le)⟩,hb⟩

end VASS.Linear
