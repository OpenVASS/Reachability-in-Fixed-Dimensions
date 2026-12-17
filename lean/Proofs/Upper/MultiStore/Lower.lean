import Proofs.Upper.MultiStore.Space
import Proofs.Upper.Eliminate.Restore

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered Linear.Grouping

variable {d M E B Q : ℕ} {W : Journey d} {f : Row d} {H K : Space d}
    {G G' w : List (Arc d)} {p : ℕ}

theorem mixed_shrink (hw : W.Priced H f E B) (hm : Mixed H f)
    (hd : dimension (zeroSpan (effects W.graph) f) + 2 ≤ dimension H) :
    W.Shrunk H M E B := by
  have hl : 1 ≤ d := by
    obtain ⟨v,_,he⟩ := hm.active
    by_contra! hn
    have hv : v = 0 := by
      funext i;have := i.isLt;omega
    exact he (by rw [hv,evaluate_zero])
  refine shrunk hw.run (fs := [f]) (Q := B) hl ?_ (le_max_left _ _)
    ((zeroSpan_le hw.space).trans wall_le) hd ?_ ?_
  · simp only [List.mem_singleton,forall_eq]
    exact fun i => Nat.le_succ_of_le (hw.size i)
  · simpa using hw.box
  · intro G hg p u hu
    exact effects_closed (zero_effects hw.sign hg) hu

theorem weak_shrink (hs : SmallSpace H M) (hw : W.Priced H f E B)
    (hf : Above H f ∨ Below H f)
    (hd : dimension (faceSpace H f) + 2 ≤ dimension H) : W.Shrunk H M E B := by
  classical
  let D := Finset.univ.filter (Vanishes H f)
  let fs := D.toList.map Eliminate.unit
  let q := faceSize d d (minorSize d M) E B
  have hl : fs.length ≤ d := by
    simpa [fs] using Finset.card_le_univ D
  refine shrunk hw.run (fs := fs) (Q := q) hl ?_ (le_max_right _ _)
    (face_le.trans wall_le) hd ?_ ?_
  · intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    intro j
    unfold Eliminate.unit;split <;> simp
  · intro g hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    have he : Vanishes H f i := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    intro u v y hu hr
    rw [Eliminate.read_unit,Int.natAbs_natCast]
    exact generated_face H f M E B _ hs hf hw.size (hw.levels u v y hu hr) (hw.box u v y hu hr) i he
  · intro G hg p u hu
    apply ((zero_face H f hf).2 _).mpr
    have hspace := effects_closed hw.space (MultiStore.down_walk hg hu)
    rw [MultiStore.effect_project] at hspace
    refine ⟨hspace,fun i hi => ?_⟩
    have hi' : Eliminate.unit i ∈ fs :=
      List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩),rfl⟩
    have he := MultiStore.closed hg hu _ hi'
    rw [cost,Eliminate.pair_unit] at he
    change ((effect u i : ℤ) : ℝ) = 0;exact_mod_cast he

theorem lower_visit : LowerVisit := by
  intro d W H f M E B hs hw hl
  rcases hl with ⟨hm,hd⟩ | ⟨hf,hd⟩
  · exact mixed_shrink hw hm hd
  · exact weak_shrink hs hw hf hd

end VASS.Ordinary.Journey
