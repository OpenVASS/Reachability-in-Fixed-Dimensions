import Proofs.Upper.Eliminate.Exact

/-! Exact reduction even when only the designated run is bounded.
Every answer below a cutoff in the smaller graph is genuine. -/

namespace VASS.Ordinary.Eliminate

open Store

variable {d n B : ℕ} {A : Instance d} {i : Fin d}

theorem BoundedRun.endpoints (h : BoundedRun A i B n) :
    A.source.stock i ≤ B ∧ A.target.stock i ≤ B := by
  obtain ⟨w,hw,_,he⟩ := h
  exact ⟨he [] w _ rfl (.nil _),he w [] _ (List.append_nil _).symm hw⟩

theorem BoundedRun.short (h : BoundedRun A i B n) : Short A n := by
  obtain ⟨w,hw,hl,_⟩ := h
  exact ⟨w,hw,hl⟩

theorem cutoff_equivalence : CutoffEquivalence := by
  intro d A i B hx hy n
  have h₀ : (Linear.read (unit i) A.source.stock).natAbs ≤ B := by simpa using hx
  have h₁ : (Linear.read (unit i) A.target.stock).natAbs ≤ B := by simpa using hy
  rw [delete_short h₀ h₁]
  constructor
  · rintro ⟨u,hu,hl⟩
    obtain ⟨hw,hb⟩ := (product_correct A.graph (unit i) B A.source A.target
      (u.map (project B))).mpr ⟨h₀,u,hu,rfl⟩
    refine ⟨_,hw,by simpa using hl,?_⟩
    intro w v y he hr
    simpa using hb w v y he hr
  · rintro ⟨w,hw,hl,hb⟩
    have he : InBox A.graph (unit i) B A.source w := by
      intro u v y h hy
      simpa using hb u v y h hy
    obtain ⟨u,hu,rfl⟩ := forward hw he
    exact ⟨_,hu,by simpa using hl⟩

end VASS.Ordinary.Eliminate
