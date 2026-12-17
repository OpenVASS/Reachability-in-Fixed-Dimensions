import Proofs.Upper.ThinBranches.Sides
import Proofs.Upper.OuterGroups.Low

/-! Keep the trimmed store when its cycle space is the whole
hyperplane. Every inactive row then has a floor. At smaller rank
it suffices to keep the edges actually used. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d r p q P L N U B M : ℕ} {G K w u v : List (Arc d)} {x y z : Config d}
  {H : Space d} {F Z J : Journey d} {i : Fin d} {W : Finset (Fin d)}
  {js : List (Journey d)} {bs : List (Arc d)} {a : Arc d}

namespace Branch

theorem projects (hg : K ⊆ box G i B) (hx : x.stock i ≤ B) (hy : y.stock i ≤ B)
    (he : u.map (project B) = w) :
    (Chain.visit ⟨K,u,up i B x,up i B y⟩).Represents G x y := by
  let J : Journey d := ⟨G,w,x,y⟩
  have ht := StoredRoute.projects (F := J) hg he
    (by change (read (Eliminate.unit i) x.stock).natAbs ≤ B; simpa using hx)
    (by change (read (Eliminate.unit i) y.stock).natAbs ≤ B; simpa using hy)
  refine ⟨rfl,rfl,?_,ht.project⟩
  intro k hk
  have h : cycleRank K < k :=
    (dim_le ((StoredRoute.lower (F := J) hg le_rfl).trans wall_le)).trans_lt hk
  exact if_neg (not_le.mpr h)

theorem make (hf : Chain.Ready P (.visit F)) (hs : cycleSpace F.graph ≤ H)
    (hr : dimension H = r+1) (hi : Active H (Eliminate.unit i))
    (h : Subpiece F x w y) (hn : w ≠ []) (hb : Limited F.graph x w i U)
    (hB : U + Exchange.radius (d+P)*(d+P) ≤ B)
    (hL : (trim F.graph x i B).length ≤ L) (hp : P ≤ L) :
    ∃ s : Chain d, LastReady r P L s ∧ s.Represents F.graph x y ∧ s.size = 1 := by
  have hub : U ≤ B := (Nat.le_add_right ..).trans hB
  have hx := (hb [] _ _ rfl (.nil _)).trans hub
  have hy := (hb _ [] _ (List.append_nil _).symm h.run).trans hub
  have ht : InBox F.graph (Eliminate.unit i) B x w :=
    fun u v z e hu => by simpa using (hb u v z e hu).trans hub
  obtain ⟨u,hu,he⟩ := Store.forward h.run ht
  let J : Journey d := ⟨F.graph,w,x,y⟩
  have hJ : J.instanceOf.stronglyConnected := strong_middle hf.2.2.1 h.run hn
  have hw : Run (trim F.graph x i B) (up i B x) u (up i B y) := Exchange.actual hJ hx hu
  obtain ⟨K,hk,hc⟩ := Private.covered_route hw.walk
  have hg := hk.graph.trans trim_sub
  have hl := hk.size.trans hL
  have hv : BoundUpdates K L :=
    fun _ ha j => (hf.2.1 _ (edge_facts (hg ha)).1 j).trans hp
  have hz := hw.restrict hk.word
  have hm := StoredRoute.lower (F := F) hg hs
  have heq : dimension (wall H (Eliminate.unit i)) = r := Nat.succ.inj (hi.dimension_eq.trans hr)
  have hd : cycleRank K ≤ r := (dim_le hm).trans_eq heq
  by_cases hkr : cycleRank K = r
  · have eq : cycleSpace K = wall H (Eliminate.unit i) :=
      equal_space hm (heq.trans hkr.symm).le
    let Z : Journey d := ⟨K,u,up i B x,up i B y⟩
    refine ⟨.visit Z,⟨route_offsets Z hl hv hz hc ?_,hd,fun _ => .inr
      (alternatives hf h hn hb hx hB hw he hk)⟩,projects hg hx hy he,rfl⟩
    intro j hj
    have ht : Plane.Parallel F.graph i j := by
      intro a ha hi'
      apply hj
      change a ∈ cycleSpace K
      rw [eq]
      exact mem_wall.mpr ⟨hs ha,by rw [unit_value,hi']⟩
    exact fun _ _ g => Exchange.floor ht _ _ (g.mono hk.graph)
  have hsub : u.dedup ⊆ K := fun _ ha => hk.word (List.mem_dedup.mp ha)
  have hsmall : cycleRank u.dedup < r :=
    (cycleRank_mono hsub).trans_lt (lt_of_le_of_ne hd hkr)
  exact ⟨.visit (support _ _ _),⟨used_support hz hl hv,hsmall.le,
    fun e => (hsmall.ne e).elim⟩,projects (hsub.trans hg) hx hy he,rfl⟩

end Branch

theorem thin_branches : ThinBranches := by
  obtain ⟨c,hc⟩ := Exchange.size
  refine ⟨c,?_⟩
  intro d r P U F H W x w y hf hs hr hj h ht
  by_cases hn : w = []
  · subst w
    have hw := h.run
    cases hw
    exact ⟨.bridge x.stock x.stock,fun i => by simp,idle _ _,rfl⟩
  obtain ⟨i,hi,hb⟩ := ht.resolve_left hn
  have hl : F.graph.length ≤ d+P := hf.1.trans (Nat.le_add_left ..)
  exact Branch.make hf hs hr (hj _ hi) h hn hb le_rfl
    ((Exchange.length hl (hc _).2).trans (Nat.le_add_left ..)) (Nat.le_add_right ..)

end VASS.Ordinary.Raw.Terminal.Outer
