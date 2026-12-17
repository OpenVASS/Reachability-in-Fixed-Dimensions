import Statements.Minima

namespace VASS.Ordinary.Raw.Minimum

open GuardMap
variable {d p q r k b L M N B R a t : ℕ} {G H w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d} {g : Fin d → Fin d} {h : Fin d → ℕ}
    {C : Fin k → List (Arc d)}

structure AtMin (g : Fin d → Fin d) (V m : Row d) : Prop where
  le : ∀ i, m (g i) ≤ V i
  eq : ∀ i, ∃ j, g j = g i ∧ V j = m (g i)
  zero : ∀ i, g i ≠ i → m i = 0

theorem minima (hg : ∀ i, g (g i) = g i) (V : Row d) : ∃ m, AtMin g V m := by
  classical
  have hm (j : Fin d) : ∃ z : ℤ,
      (g j = j → (∀ i, g i = j → z ≤ V i) ∧ ∃ i, g i = j ∧ V i = z) ∧
        (g j ≠ j → z = 0) := by
    by_cases hj : g j = j
    · let S := Finset.univ.filter fun i => g i = j
      have hh : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      obtain ⟨i,hi,he⟩ := S.exists_min_image V hh
      exact ⟨V i,fun _ => ⟨fun _ hk => he _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩),
        i,(Finset.mem_filter.mp hi).2,rfl⟩,fun h => False.elim (h hj)⟩
    exact ⟨0,fun h => False.elim (hj h),fun _ => rfl⟩
  choose m hm' using hm
  exact ⟨m,fun i => ((hm' (g i)).1 (hg i)).1 i rfl,
    fun i => ((hm' (g i)).1 (hg i)).2,fun i => (hm' i).2⟩

variable {m n V W : Row d}

theorem AtMin.shift (hv : AtMin g V m) (hw : AtMin g W n)
    (he : ∀ i j, g i = g j → V i - W i = V j - W j) (i : Fin d) :
    m (g i) - n (g i) = V i - W i := by
  obtain ⟨j,hj,ej⟩ := hv.eq i
  obtain ⟨l,hl,el⟩ := hw.eq i
  have h₁ := hw.le j
  have h₂ := hv.le l
  rw [hj] at h₁
  rw [hl] at h₂
  have := he j i hj
  have := he l i hl
  omega

theorem AtMin.change (hv : AtMin g V m) (hw : AtMin g W n)
    (he : ∀ i, (V i - W i).natAbs ≤ B) (i : Fin d) :
    (m (g i) - n (g i)).natAbs ≤ B := by
  obtain ⟨j,hj,ej⟩ := hv.eq i
  obtain ⟨l,hl,el⟩ := hw.eq i
  have h₁ := hw.le j
  have h₂ := hv.le l
  rw [hj] at h₁
  rw [hl] at h₂
  have := he j
  have := he l
  omega

end VASS.Ordinary.Raw.Minimum
