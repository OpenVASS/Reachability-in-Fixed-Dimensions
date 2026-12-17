import Statements.ProjectionRanks
import Proofs.Upper.FreshSigns.Theorem
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L s h U M B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F : Journey d} {H K : Space d} {J V W : Finset (Fin d)} {i : Fin d}
  {A : Middle d} {C : Chunk d} {t : List (Chunk d)}

theorem mask_apply (W : Finset (Fin d)) (z : Stock d) (i : Fin d) :
    mask W z i = if i ∈ W then z i else 0 := rfl

theorem mask_zero {z : Stock d} : mask W z = 0 ↔ ∀ i ∈ W, z i = 0 := by
  constructor
  · intro h i hi
    simpa [mask_apply,hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ W <;> simp [mask_apply,hi,h]

theorem silent_eq (H : Space d) (W : Finset (Fin d)) :
    silentSpace H W = H ⊓ LinearMap.ker (mask W) := by
  ext z
  rw [Submodule.mem_inf,LinearMap.mem_ker,mask_zero]
  rfl

theorem rank_sum (H : Space d) (W : Finset (Fin d)) :
    rankOn H W + dimension (silentSpace H W) = dimension H := by
  have he := ((mask W).domRestrict H).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← H.finrank_map_subtype_eq,
    Submodule.map_comap_subtype,← silent_eq] at he
  exact he

theorem mask_identity (h : Supported J H) {z : Stock d} (hz : z ∈ H) : mask J z = z := by
  funext i
  by_cases hi : i ∈ J
  · exact if_pos hi
  simp [mask_apply,hi,h _ hz i hi]

theorem rank_supported (h : Supported J H) : rankOn H J = dimension H := by
  have he : H.map (mask J) = H := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      rwa [mask_identity h hv]
    exact fun hz => ⟨z,hz,mask_identity h hz⟩
  rw [rankOn,he]

theorem supported_inj (h : Supported J H) {u v : Stock d} (hu : u ∈ H) (hv : v ∈ H)
    (he : ∀ i ∈ J, u i = v i) : u = v := by
  funext i
  by_cases hi : i ∈ J
  · exact he i hi
  exact (h _ hu _ hi).trans (h _ hv _ hi).symm

theorem rank_empty (H : Space d) : rankOn H ∅ = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply le_bot_iff.mp
  rintro z ⟨v,_,rfl⟩
  rw [show mask ∅ v = 0 from mask_zero.mpr (by simp)]
  exact Submodule.zero_mem _

end VASS.Ordinary.Raw.Terminal
