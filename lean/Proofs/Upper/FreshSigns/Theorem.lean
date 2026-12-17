import Proofs.Upper.FreshSigns.Sweep

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L s h U M B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F : Journey d} {H K : Space d} {J V W : Finset (Fin d)} {i : Fin d}
  {A : Middle d} {C : Chunk d} {t : List (Chunk d)}

theorem Fresh.Along.rev (hh : Fresh.Along G x w H L) (hr : Run G x w y) :
    Fresh.Along (back G) y (back w) H L := by
  intro u v z he hu
  have hw := hr.reverse
  rw [he] at hw
  have hv := (hw.cut_unique hu).reverse
  rw [back_back] at hv
  have h := congrArg back he
  rw [back_back,back_append] at h
  exact hh _ _ z h hv

theorem Framed.sides (hf : Framed F H L) (ha : A.Cut F W V s h U) :
    Fresh.Along F.graph F.start A.before H L ∧
    Fresh.Along (back F.graph) F.finish (back A.rest) H L := by
  have hu : Fresh.Along F.graph F.start F.word H L := hf.levels
  have hv := hu.rev hf.used.run
  rw [ha.split] at hu
  rw [ha.split,back_append] at hv
  exact ⟨hu.first.first,hv.first⟩

theorem fresh_signs : FreshSigns := by
  obtain ⟨b,hb⟩ := Fresh.budget
  refine ⟨b,?_⟩
  intro d F H J W V L s h U A hd hf hj hw hv ha B hh
  obtain ⟨hl,hr⟩ := hf.sides ha
  apply or_iff_not_imp_left.mpr
  intro he
  apply or_iff_not_imp_left.mpr
  intro he'
  exact ⟨Fresh.large hf.small hj (hb _ _ _ hd) hh ha.left hw hl he,
    Fresh.large hf.small hj (hb _ _ _ hd) hh ha.right hv hr he'⟩

end VASS.Ordinary.Raw.Terminal
