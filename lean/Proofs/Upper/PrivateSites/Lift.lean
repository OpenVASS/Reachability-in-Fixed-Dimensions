import Proofs.Upper.PrivateSites.Code

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

namespace Private

theorem lift (hr : Return G W W (marking y) y.pc w)
    (hf : F ⊆ W) (hv : BoundUpdates G L) (hb : Travel.Below F (marking y) w B) :
    ∃ g, Return (MultiStore.graph G B (units F)) W W
      (marking (MultiStore.lift B y (units F))) (MultiStore.lift B y (units F)).pc g ∧
      effect g = effect w := by
  obtain ⟨x,z,hx,hz,hw,he,_⟩ := Travel.paid hr.trace hv hr.legal 0
  obtain ⟨_,g,hg,he'⟩ := (MultiStore.correct G B (units F) x z w).mp
    ⟨hw,boxes (fun i hi => he i (hf hi)) hb⟩
  have h₀ : (MultiStore.lift B x (units F)).pc = (MultiStore.lift B y (units F)).pc := by
    apply lift_pc hx
    intro f h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    rw [Eliminate.read_unit,Eliminate.read_unit]
    exact he i (hf (Finset.mem_toList.mp hi))
  have h₁ : (MultiStore.lift B x (units F)).pc = (MultiStore.lift B z (units F)).pc :=
    lift_pc (hx.trans hz.symm) (ends_agree hw fun i hi => hr.zero _ (hf hi))
  have h₂ := hg.walk
  rw [← h₁,h₀] at h₂
  have h₃ : effect g = effect w :=
    (effect_relabel (MultiStore.control B (units F)) g).symm.trans (congrArg effect he')
  refine ⟨g,⟨h₂,?_,by rw [Restores,h₃]; exact hr.zero⟩,h₃⟩
  rw [show marking (MultiStore.lift B y (units F)) = marking y by
    unfold marking; rw [MultiStore.stock_lift]]
  apply (relabel_legal (f := MultiStore.control B (units F))).mp
  rw [show g.map (Travel.relabel (MultiStore.control B (units F))) = w from he']
  exact hr.legal

theorem commit (hl : G.length ≤ L) (hv : BoundUpdates G L) (hf : F ⊆ W)
    (hu : Run G x u y) (hw : Run G y v z)
    (hb : Travel.Below F (marking x) (u++v) B)
    (he : (MultiStore.lift B x (units F)).pc = (MultiStore.lift B z (units F)).pc)
    (hr : Return G W W (marking y) y.pc g) (hc : Travel.Below F (marking y) g B) :
    Committed G W F z.pc (marking z) (visitCap d (storedSize d L B) L) (liftRow (effect g)) := by
  have ht := boxes (G := G) (z := x) (fun _ _ => rfl) hb
  obtain ⟨_,u',hu',_⟩ := (MultiStore.correct G B (units F) x y u).mp
    ⟨hu,boxes (fun _ _ => rfl) (Placement.init hb)⟩
  obtain ⟨_,v',hv',_⟩ := (MultiStore.correct G B (units F) y z v).mp
    ⟨hw,boxes (fun _ _ => rfl) (Placement.next hb hu)⟩
  obtain ⟨g',hg',h₀⟩ := lift hr hf hv hc
  have h₁ := StoredVisit.commit (f := MultiStore.control B (units F)) hu' hv' he hg' hf
    ((MultiStore.length_bound ..).trans
      (Nat.mul_le_mul hl (Nat.pow_le_pow_right (Store.positive B) (units_length F))))
    (fun _ ha => MultiStore.edge ha) (fun _ _ h => restores_units (List.Subset.refl _) h) hv
  have h₂ : ∀ a ∈ units F, (Linear.read a z.stock).natAbs ≤ B :=
    fun _ h => ht _ h _ [] _ (List.append_nil _).symm (hu.append hw)
  rw [control_lift h₂,h₀,show marking (MultiStore.lift B z (units F)) = marking z by
    unfold marking;rw [MultiStore.stock_lift]] at h₁
  exact h₁

end Private
end VASS.Ordinary.Raw.Terminal
