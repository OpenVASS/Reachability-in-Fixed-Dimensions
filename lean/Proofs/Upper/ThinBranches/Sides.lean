import Proofs.Upper.ThinBranches.Bridges
import Proofs.Upper.StripCells.Weak
import Proofs.Upper.MiddleList.Theorem
import Proofs.Upper.OuterPorts.Active

/-! A full old component pays the floors at either end of every
nonempty subpiece. A weakly signed reading gives a local bound on
all subgraphs. A mixed reading gives a uniform bound on bridges. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d r p q P L N U B M : ℕ} {G K w u v : List (Arc d)} {x y z : Config d}
  {H : Space d} {F Z J : Journey d} {i : Fin d} {W : Finset (Fin d)}
  {js : List (Journey d)} {bs : List (Arc d)} {a : Arc d}

namespace Branch

theorem paid (hf : Chain.Ready P (.visit F)) (h : Subpiece F x w y) :
    Raw.Paid ⟨F.graph,w,x,y⟩ := by
  obtain ⟨_,_,_,hr,hc⟩ := hf
  obtain ⟨u,v,_,hu,_,hv⟩ := h
  intro j hj
  have hs : Silent F.graph j := hj
  exact ⟨(Line.supported_floor hr hc hs).next hu,
    (Line.supported_floor hr.reverse (back_subset hc) hs.reverse).next hv.reverse⟩

theorem weak (hl : G.length ≤ P) (hv : BoundUpdates G P) (hh : ¬BothSigns G i)
    (hg : Z.graph ⊆ box G i B) : LocalBound Z P := by
  refine ⟨fun e he => hv (project B e) (edge_facts (hg he)).1,?_⟩
  intro Q hq J hj
  let p := control B J.start.pc
  have hs : Slot.inside G p ⊆ G := fun _ he => (Slot.inside_mem.mp he).1
  have ht {u} (h : SimpleCycle (Slot.inside G p) u) : SimpleCycle G u := by
    obtain ⟨⟨q,hw⟩,he⟩ := h
    exact ⟨⟨q,hw.mono hs⟩,he⟩
  apply le_trans _ hl
  apply Private.small (hq.trans hg) hj (SameComponent.self _ p)
  rintro ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩
  exact hh ⟨⟨u,ht hu,eu⟩,⟨v,ht hv,ev⟩⟩

theorem alternatives (hf : Chain.Ready P (.visit F)) (h : Subpiece F x w y)
    (hn : w ≠ []) (hb : Limited F.graph x w i U) (hx : x.stock i ≤ B)
    (hB : U + Exchange.radius (d+P)*(d+P) ≤ B)
    (hw : Run (trim F.graph x i B) (up i B x) u (up i B y))
    (he : u.map (project B) = w)
    (hk : RouteSupport (trim F.graph x i B) (up i B x).pc u K) :
    LocalBound ⟨K,u,up i B x,up i B y⟩ P ∨ FewBridges K u P := by
  by_cases hi : BothSigns F.graph i
  · right
    obtain ⟨js,bs,ht⟩ := component_split _ _ _ _ hw
    apply FewBridges.support hk ht
    let J : Journey d := ⟨F.graph,w,x,y⟩
    have hs : J.instanceOf.stronglyConnected := strong_middle hf.2.2.1 h.run hn
    have hv : BoundUpdates J.graph (d+P) := fun _ ha j =>
      (hf.2.1 _ ha j).trans (Nat.le_add_left ..)
    exact Exchange.bridge_count hs (paid hf h) (Nat.le_add_right ..)
      (hf.1.trans (Nat.le_add_left ..)) hv hi hx hB hw (Exchange.limited (J := J) hx hb he) ht
  exact .inl (weak hf.1 hf.2.1 hi (hk.graph.trans trim_sub))

end Branch
end VASS.Ordinary.Raw.Terminal.Outer
