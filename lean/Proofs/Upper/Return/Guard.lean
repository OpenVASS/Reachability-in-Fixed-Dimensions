import Proofs.Upper.Return.Relabel
import Proofs.Upper.Return.Gap
import Proofs.Upper.Eliminate.Restore

namespace VASS.Ordinary.Travel

variable {d p q V L A M B : ℕ} {G H w u v : List (Arc d)} {S F U : Finset (Fin d)}
    {x : Row d} {D : Lift d} {z y : Config d}

theorem preserve (h : Walk H p w p) (hs : H ⊆ w) (hl : Legal F x w)
    (hz : ∀ v, Walk H p v p → Restores F v) (hv : Walk H p v p) : Legal F x v := by
  rintro u b rfl i hi
  obtain ⟨q,hu,hb⟩ := hv.cut
  have he : q ∈ w.map Arc.src ++ [p] := by
    rcases List.mem_append.mp hb.start with hq | hq
    · exact List.mem_append_left _ (List.map_subset Arc.src (hb.subset.trans hs) hq)
    · exact List.mem_append_right _ hq
  obtain ⟨a,c,ha,_,hc⟩ := h.endpoint he
  have he₁ := hz _ h i hi
  have he₂ := hz _ (hu.append hc) i hi
  rw [ha,effect_append] at he₁
  rw [effect_append] at he₂
  rw [show effect u i = effect a i by omega]
  exact hl a c ha i hi

noncomputable def units (F : Finset (Fin d)) := F.toList.map Eliminate.unit

theorem units_length (F : Finset (Fin d)) : (units F).length ≤ d := by
  simpa [units] using Finset.card_le_univ F

theorem unit_mem {i : Fin d} (hi : i ∈ F) : Eliminate.unit i ∈ units F :=
  List.mem_map.mpr ⟨_,Finset.mem_toList.mpr hi,rfl⟩

theorem restores_units (hg : H ⊆ MultiStore.graph G B (units F)) (hw : Walk H p w p) :
    Restores F w := by
  intro i hi
  have hs := MultiStore.closed hg hw _ (unit_mem hi)
  rwa [cost,Eliminate.pair_unit] at hs

theorem boxes (hs : ∀ i ∈ F, stocks z i = x i)
    (hb : Below F x w B) : ∀ a ∈ units F, Store.InBox G a B z w := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hi' := Finset.mem_toList.mp hi
  intro u v b he h
  rw [Eliminate.read_unit,Int.natAbs_natCast]
  have hv := hb _ _ he i hi'
  rw [← hs _ hi',stocks,← h.effect_eq] at hv
  exact_mod_cast hv

theorem ends_agree (hw : Run G z w y) (hz : Restores F w) :
    ∀ a ∈ units F, Linear.read a z.stock = Linear.read a y.stock := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  simp only [Eliminate.read_unit,hw.effect_eq,hz _ (Finset.mem_toList.mp hi),add_zero]

end VASS.Ordinary.Travel
