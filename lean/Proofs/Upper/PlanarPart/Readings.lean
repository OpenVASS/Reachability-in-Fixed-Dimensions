import Statements.PlanarPart
import Proofs.Upper.ContactBands.Theorem
import Proofs.Upper.StoredLabels.Theorem
import Proofs.Upper.ProjectedPart.Cost

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n L E X T M U B l p r b c N K s h : ℕ} {G w u v : List (Arc d)}
    {W F D : Finset (Fin d)} {x y z : Config d} {A : Chunk d}
    {H : Space d} {t us vs : List (Site d)} {Y : Site d} {i : Fin d}
    {m : Fin n → Stock d} {a : Fin n → ℝ} {α : Stock d}

namespace StockPath

def peak (A : Chunk d) (r : ℕ) (i : Fin d) :=
  (Finset.range (r+1)).sup fun b => (marking A.start i + effect (A.word.take b) i).toNat

theorem peak_mono (A : Chunk d) : Monotone (peak A) :=
  fun _ _ h _ => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

theorem small_peak (h : SmallThrough (peak A) F r X) :
    Below F (marking A.start) (A.word.take r) X := by
  intro u v e i hi
  have he : u.length ≤ r := by
    have h' := List.length_take_le r A.word
    rw [e,List.length_append] at h'
    omega
  have hu : A.word.take u.length = u := by
    have h' := congrArg (List.take u.length) e
    rwa [List.take_take,min_eq_left he,List.take_left] at h'
  have ht : (marking A.start i + effect (A.word.take u.length) i).toNat ≤ X :=
    (Finset.le_sup (f := fun b => (marking A.start i + effect (A.word.take b) i).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))).trans (h _ hi)
  rw [hu] at ht
  exact Int.toNat_le.mp ht

theorem hit_peak (hw : Run G A.start A.word A.finish) (he : T ≤ peak A r i) :
    Reaches (marking A.start) (A.word.take r) i T := by
  unfold peak at he
  obtain ⟨b,hb,h⟩ := Finset.exists_mem_eq_sup (Finset.range (r+1))
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun b => (marking A.start i + effect (A.word.take b) i).toNat)
  rw [h] at he
  have h₁ : b ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  have h₂ : A.word.take b <+: A.word.take r := by
    simpa only [List.take_take,min_eq_left h₁] using List.take_prefix b (A.word.take r)
  obtain ⟨v,hv⟩ := h₂
  refine ⟨_,_,hv.symm,(Int.le_toNat ?_).mp he⟩
  obtain ⟨z,hz⟩ := CutStock.state hw b
  exact (actual hz (S := Finset.univ) (fun _ _ => rfl)).finish i (Finset.mem_univ _)

def available (G : List (Arc d)) (A : Chunk d) (M T : ℕ)
    (k : Fin A.word.length) (v : Stock d) :=
  ∃ Y, SiteAt G A M T k Y ∧ Y.move = v

theorem chord_conic {P : Stock d → Prop} {j k : Fin n} (hj : j < k)
    (hp : ∀ u, j < u → u ≤ k → Conic P (m u)) (ha : ∀ u, 0 ≤ a u) :
    Conic P (chord m a (j.val+1) (k.val+1)) := by
  rw [chord,pos,pos,beforeSum,beforeSum,← Finset.sum_sub_distrib]
  apply Conic.sum
  intro i _
  by_cases h : i.val < j.val+1
  · rw [if_pos h,if_pos (by omega : i.val < k.val+1),sub_self]
    exact Conic.zero _
  rw [if_neg h,sub_zero]
  split
  · apply Conic.scale _ (ha i)
    exact hp i (by omega) (by omega)
  exact Conic.zero _

end StockPath
end VASS.Ordinary.Raw.Terminal
