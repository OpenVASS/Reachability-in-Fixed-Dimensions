import Proofs.Upper.SupportedMixed.Count
import Proofs.Upper.MixedProjection.Geometry

/-! The visit bound adds just one finite interval of labels per old
control. Its size is independent of the height stored in the product. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F I D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {i j : Fin d} {A' J Z : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

open Store Exchange

theorem supported_projection :
    ∃ c, ∀ {d : ℕ} (J : Journey d) (W : Finset (Fin d)) (i : Fin d) (L B E : ℕ),
      d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
      Support.Supported J → Support.LocalMotion J i E → Limited J.graph J.start J.word i B →
      ∃ (Z : Journey d) (f : ℕ → ℕ), ∃ js bs,
        Z.graph.length ≤ (B+1)*elementary c L ∧ BoundUpdates Z.graph L ∧
        ExactRun J.graph Z.graph f {i} J.start J.finish J.word Z.start Z.finish Z.word ∧
        InactiveRows Z.graph Z.start (W \ working (silentSpace (cycleSpace J.graph) {i}) W) ∧
        ComponentRoute Z.graph Z.start Z.word Z.finish js bs ∧
        js.length ≤ L*(E+1) + elementary c L := by
  obtain ⟨c,hc⟩ := Exchange.size
  refine ⟨c,?_⟩
  intro d J W i L B E hd hl hv hs hi hb
  let N := B+radius L*L
  have hn : B ≤ N := Nat.le_add_right ..
  have hx := (hb [] _ _ rfl (.nil _)).trans hn
  have hy := (hb _ [] _ (List.append_nil _).symm hs.run).trans hn
  have ht : InBox J.graph (Eliminate.unit i) N J.start J.word := by
    intro u v z h hu
    simpa using (hb u v z h hu).trans hn
  obtain ⟨u,hu,hp⟩ := Store.forward hs.run ht
  have hr := hs.actual hx hu
  obtain ⟨js,bs,hroute⟩ := component_split _ _ _ _ hr
  have hf := MixedProduct.exact_trim J.graph J.start i N
  have hb' := Exchange.limited hx hb hp
  refine ⟨stored J i N u,control N,js,bs,Exchange.length hl (hc L).2,?_,
    ⟨hf,hr,control_pack _ (by simpa using hx),control_pack _ (by simpa using hy),rfl,rfl,hp⟩,
    MixedProduct.trim_inactive ..,hroute,?_⟩
  · exact fun _ h j => hv _ (hf.edge _ h) j
  exact (Support.visits_le hs hd hl hv hi hp hx le_rfl hr hb' hroute).trans
    (Nat.add_le_add_left (hc L).1 _)

end VASS.Ordinary.Raw.Terminal
