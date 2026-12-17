import Statements.Central
import Proofs.Upper.Lattice.Counts
import Proofs.Upper.Minors.Block

namespace VASS.Linear

theorem entry_minors : EntryMinors := by
  classical
  intro I J _ A M ha
  have he : BlockBound A Finset.univ ∅ 1 := by
    intro n r c hr _
    cases n with
    | zero => rw [Matrix.det_isEmpty];decide
    | succ n => exact (hr 0 (Finset.mem_univ _)).elim
  have hb := he.rows (Nat.succ_pos (Fintype.card J)) (Nat.le_succ _) (Nat.succ_pos M)
    (fun j _ i => Nat.le_succ_of_le (ha j i))
  rw [Finset.card_univ,mul_one] at hb
  exact fun n r c => hb n r c (by simp) (by simp)

namespace InSpace

variable {I J : Type} {A : J → I → ℤ} {v w : J → ℤ}

theorem zero : InSpace A (fun _ => 0) := by
  simpa only [InSpace,Int.cast_zero] using (columnSpace A).zero_mem

theorem add (h : InSpace A v) (g : InSpace A w) : InSpace A (fun j => v j + w j) := by
  simp only [InSpace,Int.cast_add] at *
  exact (columnSpace A).add_mem h g

theorem sub (h : InSpace A v) (g : InSpace A w) : InSpace A (fun j => v j - w j) := by
  simp only [InSpace,Int.cast_sub] at *
  exact (columnSpace A).sub_mem h g

theorem column (i : I) : InSpace A (fun j => A j i) := Submodule.subset_span ⟨i,rfl⟩

theorem inventory [Fintype I] (A : J → I → ℤ) (n : I → ℕ) :
    InSpace A (fun j => read (A j) n) := by
  apply inSpace_iff.mpr
  refine ⟨fun i => (n i : ℚ),fun j => ?_⟩
  simp [read,mul_comm]

end InSpace
end VASS.Linear
