import Statements.MixedProjection
import Proofs.Upper.MixedProjection.Geometry

/-! Carry the original mixed-store count through the projected
rank calculation. Full components are taken before any further
restriction to visited edges. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F I D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {i j : Fin d} {A' J Z : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

open Store Exchange

theorem mixed_projection : MixedProjection := by
  obtain ⟨c,hc⟩ := Exchange.size
  refine ⟨c,?_⟩
  intro d J W i L B hd hl hv hs hw hf hW hi hb
  let M := elementary c L
  let N := B+radius L*L
  have hn : B ≤ N := Nat.le_add_right ..
  have hx := (hb [] _ _ rfl (.nil _)).trans hn
  have hy := (hb _ [] _ (List.append_nil _).symm hw).trans hn
  have ht : InBox J.graph (Eliminate.unit i) N J.start J.word := by
    intro u v z h hu
    simpa using (hb u v z h hu).trans hn
  obtain ⟨u,hu,hp⟩ := Store.forward hw ht
  have hr := Exchange.actual hs hx hu
  obtain ⟨js,bs,hroute⟩ := component_split _ _ _ _ hr
  have hmap := MixedProduct.exact_trim J.graph J.start i N
  have hd' : ({i} : Finset (Fin d)) ⊆ W := Finset.singleton_subset_iff.mpr hW
  have h₁ := MixedProduct.live_rank hi
  have h₂ := hmap.rank le_rfl hd'
  have hf' := MixedProduct.trim_inactive J.graph J.start i N W
  have hb' := Exchange.limited hx hb hp
  refine ⟨stored J i N u,control N,
    ⟨hmap,hr,control_pack _ (by simpa using hx),control_pack _ (by simpa using hy),rfl,rfl,hp⟩,
    Exchange.reduce hv (Exchange.live hi) hx hy hr (Exchange.length hl (hc L).2),hb',?_,hf',
    js,bs,hroute,(bridge_count hs hf hd hl hv hi hx le_rfl hr hb' hroute).trans (hc L).1,?_⟩
  · exact (Nat.add_le_add_left h₁ _).trans h₂
  intro A ha ht
  have hmap' := hmap.restrict (hroute.slots _ ha).sub
  have ht' := ht.trans (Nat.add_le_add_left h₁ _)
  have he := hmap'.working_eq le_rfl hd' ht'
  refine ⟨hmap'.image le_rfl hd' ht',he,?_⟩
  rw [he]
  exact hf'.inside hroute ha hr

end VASS.Ordinary.Raw.Terminal
