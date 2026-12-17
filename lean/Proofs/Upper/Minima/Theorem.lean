import Proofs.Upper.Minima.Construct
import Proofs.Upper.Minima.Controls

namespace VASS.Ordinary.Raw

open Minimum Chain Bounds

theorem group_minima : Minima := by
  have h := elementary_start (id : ℕ → ℕ)
  have hw := ((h.mul h).add (.const 1)).pow h
  obtain ⟨c,hc⟩ := (hw.add (hw.mul h)).add ((Within.const 4).mul (hw.mul (h.mul h)))
  refine ⟨c,?_⟩
  intro d J L hd hj B
  have h₀ : L ≤ B := (Nat.le_add_right ..).trans (elementary_ge c L)
  have hb : Minimum.bound ((L*L+1)^L) L ≤ B := hc L
  have hj' := hj
  obtain ⟨hl,hv,hh,hr,_⟩ := hj'
  obtain ⟨k,C,hC,_⟩ := list_cycles J.graph hl
  obtain ⟨g,hg⟩ := choose_partition hC (weights C)
  obtain ⟨f,s,X,hf,hf',hs,hm,ht,hx,hu⟩ := construct hh hl hv hg
    (weight_bound hd hl hv hC) (weight_pos _)
  obtain ⟨Y,hY,hy⟩ := GuardMap.forward hs ht hx hr
  have hp : Separated (J.graph.map f.edge) := separated hs hC (by rw [hf];exact hg) hf'
  refine ⟨Minimum.project J f X Y,Minimum.ready hj hx hy hY hu hb h₀,
    List.length_map f.edge,GuardMap.rank_equality _ _ hs,hp, f,s,hs,?_,rfl,rfl,hx,hy⟩
  exact ⟨fun i => (hm.1 i).trans hb,fun p i => (hm.2 p i).trans hb⟩

end VASS.Ordinary.Raw
