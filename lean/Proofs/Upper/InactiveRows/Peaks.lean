import Proofs.Upper.InactiveRows.Floors

/-! On prepared graphs the peak predicate on the retained waiting set
is equivalent at each cut. Private offers can be restricted even before
preparing the floors. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}

theorem Raised.restrict (h : Raised G W p α T w i) (hs : D ⊆ W) :
    Raised G D p α T w i := by
  induction h with
  | peak h => exact .peak h
  | edge _ ih => exact .edge ih
  | circuit hu hv hl hn _ he ih =>
    refine .circuit hu hv hl hn ?_ he
    intro j hj
    obtain ⟨hd,hf⟩ := Finset.mem_sdiff.mp hj
    exact ih j (Finset.mem_sdiff.mpr ⟨hs hd,hf⟩)

theorem InactiveRows.raised (hf : InactiveRows G x (W \ D))
    (h : Raised G D x.pc (marking x) T w i) :
    Raised G W x.pc (marking x) T w i := by
  induction h with
  | peak h => exact .peak h
  | edge _ ih => exact .edge ih
  | @circuit u v F q i hu hv hl hn _ he ih =>
    refine .circuit (F := F ∪ (W \ D)) hu hv ?_ ?_ ?_ he
    · intro a b e j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · exact hl a b e j hj
      exact hf.detour hu hv a b e j hj
    · intro j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · exact hn j hj
      exact (hf.closed hv j hj).ge
    intro j hj
    obtain ⟨hw,hj⟩ := Finset.mem_sdiff.mp hj
    have h₁ : j ∉ F := fun he => hj (Finset.mem_union.mpr (.inl he))
    have h₂ : j ∈ D :=
      of_not_not fun he => hj (Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨hw,he⟩)))
    exact ih j (Finset.mem_sdiff.mpr ⟨h₂,h₁⟩)

theorem raised_kernel_iff
    (hf : InactiveRows G A.start (A.waiting \ working (silentSpace H D) A.waiting)) :
    RaisedOnKernel G H D A T n ↔ AllRaised G (A.keep (working (silentSpace H D) A.waiting)) T n := by
  constructor
  · intro h i hi
    obtain ⟨hw,hv⟩ := mem_working.mp hi
    exact (h i hw hv).restrict (working_sub ..)
  intro h i hw hv
  exact hf.raised (h i (mem_working.mpr ⟨hw,hv⟩))

theorem OfferedAt.keep (ho : OfferedAt G A n β) (hd : D ⊆ A.waiting) :
    OfferedAt G (A.keep D) n β := by
  obtain ⟨x,hx,h⟩ := ho
  refine ⟨x,hx,?_⟩
  apply Conic.mono h
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,⟨hw.trace,fun u v e i hi => hw.legal u v e i (hd hi),
    fun i hi => hw.zero i (hd hi)⟩,rfl⟩

theorem OfferedList.keep (ho : OfferedList G A a b m₀) (hd : D ⊆ A.waiting) :
    OfferedList G (A.keep D) a b m₀ := by
  induction ho with
  | nil h => exact .nil h
  | cons h₁ h₂ hv _ ih => exact .cons h₁ h₂ (hv.keep hd) ih

end VASS.Ordinary.Raw.Terminal
