import Proofs.Upper.Blocks.Partition

namespace VASS.Linear

namespace Tally

abbrev Cube (d M : ℕ) := Fin d → Fin (2*M+1)

variable {d M : ℕ}

def encode (M : ℕ) (v : Fin d → ℤ) : Cube d M :=
  fun i => ⟨(v i + M).toNat % (2*M+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def value (i : Fin d) (a : Cube d M) : ℤ := (a i).val - (M : ℤ)

theorem value_encode {v : Fin d → ℤ} {i : Fin d} (h : (v i).natAbs ≤ M) :
    value i (encode M v) = v i := by
  simp only [value,encode,Nat.mod_eq_of_lt (by omega : (v i + M).toNat < 2*M+1)]
  omega

theorem fits_value : Fits M (@value d M) := by
  intro i a
  have := (a i).isLt
  unfold value;omega

theorem cube_card : Fintype.card (Cube d M) = (2*M+1)^d := by
  unfold Cube;rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem read_signature {α : Type} {f : α → Fin d → ℤ} {l : List α}
    (h : ∀ a ∈ l, ∀ i, (f a i).natAbs ≤ M) (i : Fin d) :
    read (value i) (counts (encode M ∘ f) l) = (l.map fun a => f a i).sum := by
  rw [weighted]
  exact congrArg List.sum (List.map_congr_left fun a ha => value_encode (h a ha i))

end Tally

open Tally in
theorem zero_sum_partition : ZeroSumPartition := by
  intro α d f l M h hz
  have he : Kernel value (counts (encode M ∘ f) l) :=
    fun i => (read_signature h i).trans (hz i)
  obtain ⟨ps,hp,hb⟩ := pieces _ _ fits_value _ he
  refine ⟨ps,hp,fun b h' => ?_⟩
  obtain ⟨hl,hz'⟩ := hb b h'
  rw [cube_card,Fintype.card_fin] at hl
  refine ⟨hl,fun i => ?_⟩
  have hi : b ⊆ l := fun _ ha => hp.symm.subset (List.mem_flatten.mpr ⟨_,h',ha⟩)
  exact (read_signature (l := b) (f := f) (fun a ha => h a (hi ha)) i).symm.trans (hz' i)

end VASS.Linear
