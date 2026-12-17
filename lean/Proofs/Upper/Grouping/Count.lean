import Proofs.Upper.Grouping.Representatives

/-! Keep the first full visit from each class of positively proportional
restrictions. Its group contains all visits in the class. -/

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g b : Price d} {x y : Stock d}

variable {s : ℕ} {C : Finset (Stock d)} {Z : Fin s → Set (Stock d)}
    {r : Fin s → Price d} {i j k : Fin s} {S : Finset (Fin s)}

theorem group_count : GroupCount := by
  classical
  intro d s H C Z r h
  let S := Finset.univ.filter (First H Z r)
  have he (i) : i ∈ S ↔ First H Z r i := by simp [S]
  have hf (i) (hi : i ∈ S) := (he i).mp hi
  refine ⟨S,h.bound hf,fun i hi => (hf i hi).1,
    fun i hi => h.connected (hf i hi).1,
    fun i hi j hj => (hf i hi).disjoint (hf j hj),
    fun i hi => h.space (hf i hi).1,?_,?_⟩
  · intro i _ j hj
    have hw := Aligned.wall_eq hj
    exact ⟨hw,fun hm => h.mixed_eq hm hw⟩
  · intro j
    rcases h.cases j with hj | hj
    · obtain ⟨i,hi,hb⟩ := first_exists hj
      exact .inl ⟨i,(he i).mpr hi,hb⟩
    · exact .inr hj

end VASS.Linear.Grouping
