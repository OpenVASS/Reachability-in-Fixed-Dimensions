import Statements.ReservedWord
import Proofs.Upper.FormalShare.Theorem
import Proofs.Upper.LongWord.Theorem
import Proofs.Upper.ShiftOpening.Approximation

/-! The waiting projection can be retained while the silent
space is reduced to that of the actual graph. This supplies a
small description even if none was known for the given space. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}

theorem preserve_projection (ht : H₀ ≤ H) (W : Finset (Fin d)) :
    ∃ V, H₀ ≤ V ∧ V ≤ H ∧ rankOn V W = rankOn H W ∧
      silentSpace V W = silentSpace H₀ W ∧
      ∀ x ∈ H, ∃ y ∈ V, mask W y = mask W x := by
  let U := silentSpace H W
  obtain ⟨K,hK⟩ := (H₀ ⊔ U).exists_isCompl
  let V := H₀ ⊔ (H ⊓ K)
  have hV : V ≤ H := sup_le ht inf_le_left
  have hm (x : Stock d) (hx : x ∈ H) : ∃ y ∈ V, mask W y = mask W x := by
    have hx' : x ∈ H₀ ⊔ U ⊔ K := by rw [hK.sup_eq_top];exact Submodule.mem_top
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx'
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hu
    have h : v ∈ H := (H.add_mem_iff_right (H.add_mem (ht hy) hz.1)).mp hx
    exact ⟨y+v,Submodule.add_mem_sup hy (show v ∈ H ⊓ K from ⟨h,hv⟩),
      by rw [map_add,map_add,map_add,mask_zero.mpr hz.2,add_zero]⟩
  refine ⟨V,le_sup_left,hV,le_antisymm (rankOn_le hV _) ?_,?_,hm⟩
  · apply dim_le
    rintro _ ⟨x,hx,rfl⟩
    exact hm x hx
  refine le_antisymm ?_ (fun _ h => ⟨(show H₀ ≤ V from le_sup_left) h.1,h.2⟩)
  intro x hx
  have hu : x ∈ U := ⟨hV hx.1,hx.2⟩
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx.1
  have hm : z ∈ H₀ ⊔ U := by
    have h : y+z ∈ H₀ ⊔ U := (show U ≤ H₀ ⊔ U from le_sup_right) hu
    exact (Submodule.add_mem_iff_right _ ((show H₀ ≤ H₀ ⊔ U from le_sup_left) hy)).mp h
  have h : z = 0 := Submodule.disjoint_def.mp hK.disjoint z hm hz.2
  exact ⟨by simpa [h] using hy,hx.2⟩

theorem smaller_scene (sc : Scene G A H L) :
    ∃ V ≤ H, Scene G A V (L+L*L) ∧ rankOn V A.waiting = rankOn H A.waiting ∧
      SmallKernel (silentSpace V A.waiting) (L+L*L) := by
  obtain ⟨V,hg,hv,he,hsl,hm⟩ := preserve_projection sc.space A.waiting
  have hl : L ≤ L+L*L := Nat.le_add_right ..
  refine ⟨V,hv,⟨sc.dim.trans hl,sc.length.trans hl,fun _ h j =>
    (sc.updates _ h j).trans hl,hg,sc.run,fun _ h => (sc.entry _ h).trans hl,?_⟩,he,?_⟩
  · intro i hi
    obtain ⟨x,hx,hne⟩ := sc.active i hi
    obtain ⟨y,hy,hxy⟩ := hm x hx
    refine ⟨y,hy,?_⟩
    have h : y i = x i := by simpa [mask_apply,hi] using congrFun hxy i
    simpa only [unit_value,h] using hne
  exact (show SmallKernel (silentSpace V A.waiting) (L*L) from
    ⟨_,_,Shift.small_cycles le_rfl sc.length sc.updates,hsl⟩).mono (Nat.le_add_left ..)

end VASS.Ordinary.Raw.Terminal.Redemption
