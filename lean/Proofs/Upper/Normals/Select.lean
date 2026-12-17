import Proofs.Upper.Normals.Eliminate

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g : Price d} {x y : Stock d}

variable {M N E B Q : ℕ} {S : Set (Price d)} {a b : Price d}

variable {Z : Set (Stock d)}

theorem SmallEffects.span (h : SmallEffects Z M) : SmallSpace (Submodule.span ℝ Z) M := by
  let T := {a : Price d | PriceBound a M ∧ liftRow a ∈ Z}
  refine ⟨T,fun _ ha => ha.1,?_⟩
  have he : liftRow '' T = Z := by
    ext v
    constructor
    · rintro ⟨a,ha,rfl⟩;exact ha.2
    · intro hv
      obtain ⟨a,ha,rfl⟩ := h v hv
      exact ⟨a,⟨ha,hv⟩,rfl⟩
  rw [he]

theorem orient (hf : Active H f) (hg : Active H g) (hle : wall H f ≤ wall H g)
    (hb : PriceBound g N) : ∃ u, PriceBound u N ∧ Aligned H u f := by
  have h₁ := hf.dimension_eq
  have h₂ := hg.dimension_eq
  obtain ⟨t,ht,h⟩ := proportional hf hg (equal_space hle (by omega))
  rcases lt_or_gt_of_ne ht with hn | hp
  · refine ⟨-g,fun i => by simpa using hb i,Aligned.symm ⟨-t,neg_pos.mpr hn,?_⟩⟩
    intro x hx;rw [Visits.eval_neg,h x hx,neg_mul]
  · exact ⟨g,hb,Aligned.symm ⟨t,hp,h⟩⟩

theorem normal_from_span (hf : Active H f) (hs : SmallSpace (wall H f) M) :
    ∃ u, PriceBound u (minorSize d M) ∧ Aligned H u f := by
  obtain ⟨A,ha,hd⟩ := small_equations _ M hs
  obtain ⟨x,hx,hn⟩ := hf
  have he : ∃ i, evaluate (A i) x ≠ 0 := by
    by_contra! he
    exact hn (mem_wall.mp ((hd x).mpr he)).2
  obtain ⟨i,hi⟩ := he
  exact orient ⟨x,hx,hn⟩ ⟨x,hx,hi⟩ (fun y hy =>
    mem_wall.mpr ⟨wall_le hy,(hd y).mp hy i⟩) (ha i)

theorem normal_from_face (hf : Active H f) (hs : Above H f ∨ Below H f)
    (hd : dimension (faceSpace H f) + 1 = dimension H) (M : ℕ) :
    ∃ u, PriceBound u (minorSize d M) ∧ Aligned H u f := by
  obtain ⟨i,t,_,_,he,hw⟩ := facet H f hf hs hd
  have ha : Active H (Visits.unitRow i) := by
    obtain ⟨x,hx,hn⟩ := hf
    refine ⟨x,hx,fun h => hn ?_⟩
    rw [Visits.eval_unit] at h
    rw [he _ hx,h,mul_zero]
  apply orient hf ha
  · intro x hx
    obtain ⟨hx',hz⟩ := (hw x).mp hx
    exact mem_wall.mpr ⟨hx',by rw [Visits.eval_unit,hz]⟩
  · intro j
    unfold Visits.unitRow;split
    · exact minor_pos _ _
    · exact Nat.zero_le _

theorem Aligned.active (h : Aligned H f g) (ha : Active H g) : Active H f := by
  obtain ⟨t,_,ht⟩ := h
  obtain ⟨v,hv,he⟩ := ha
  exact ⟨v,hv,fun hz => he (by rw [ht v hv,hz,mul_zero])⟩

theorem group_normal : GroupNormal := by
  intro d H Z f M hs hm hz hf hu
  have hn : ∃ u, PriceBound u (minorSize d M) ∧ Aligned H u f := by
    rcases hu with ⟨_,he⟩ | ⟨ha,he⟩
    · have hd := hf.dimension_eq
      have hw : zeroSpan Z f = wall H f := equal_space (zeroSpan_le hm) (by omega)
      apply normal_from_span hf
      rw [← hw]
      exact SmallEffects.span (fun v hv => hz v hv.1)
    · exact normal_from_face hf ha he M
  obtain ⟨u,hb,ha⟩ := hn
  exact ⟨u,hb,ha.active hf,ha,ha.wall_eq,wall_generators _ _ _ _ hs (ha.active hf) hb⟩

end VASS.Linear.Grouping
