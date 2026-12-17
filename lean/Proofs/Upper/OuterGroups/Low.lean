import Statements.OuterGroups
import Proofs.Upper.ThinStore.Middle
import Proofs.Upper.Return.Relabel

/-! Project a simultaneous store through both variable ports. The
supported product loses at least two ranks, even without a level. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Chain Linear Linear.Ordered Linear.Grouping

variable {d l r L P M R E B U K X Y : ℕ} {F Z : Journey d}
  {A : Middle d} {T : Track d l} {I : Panel d l r} {H : Space d}
  {G w u v : List (Arc d)} {x y z : Config d} {f : Row d}
  {C : Finset (Stock d)} {S : Finset (Fin l)} {J V W : Finset (Fin d)}
  {s t : Chain d} {g : Fin l → Row d} {ρ : Fin l → Journey.Representatives d}

theorem used_support (h : Run G x w y) (hl : G.length ≤ K) (hu : BoundUpdates G K) :
    Used (support x w y) K := by
  have hs : w.dedup ⊆ G := fun _ ha => h.subset (List.mem_dedup.mp ha)
  exact ⟨(clamp_length (List.nodup_dedup _) hs).trans hl,fun _ ha => hu _ (hs ha),
    h.restrict (fun _ ha => List.mem_dedup.mpr ha),.inl (fun _ ha => List.mem_dedup.mp ha)⟩

theorem forget_stock {fs : List (Row d)} (h : ∀ f ∈ fs, (read f x.stock).natAbs ≤ B)
    (t : Stocking d) :
    MultiStore.forget B fs (Journey.atStock (MultiStore.lift B x fs) t) = Journey.atStock x t :=
  congrArg (fun p => Config.mk p t) (Travel.control_lift h)

theorem lower_visit (h : Run Z.graph Z.start Z.word Z.finish) (hs : Z.graph ⊆ G)
    (hl : Z.graph.length ≤ P) (hu : BoundUpdates Z.graph P)
    (hz : Z.Shrunk H (P*P) U B)
    (hk : P + P * Store.width (Journey.capacity d (P*P) U B) ^ d ≤ K) :
    ∃ W, Ready H K (.visit W) ∧ (Chain.visit W).Represents G Z.start Z.finish ∧
      above (dimension H - 1) (.visit W) = 0 := by
  obtain ⟨fs,Q,V,_,_,_,hV,hd,hsize,hb,⟨u,hr,_⟩,hzero⟩ := hz
  let W := support (MultiStore.lift Q Z.start fs) u (MultiStore.lift Q Z.finish fs)
  have hw : W.graph ⊆ MultiStore.graph Z.graph Q fs :=
    fun _ ha => hr.subset (List.mem_dedup.mp ha)
  have hlen := hsize.trans (Nat.mul_le_mul_right _ hl)
  have hu' : BoundUpdates (MultiStore.graph Z.graph Q fs) K :=
    fun _ ha i => (hu _ (MultiStore.edge ha) i).trans (by omega)
  have hspace : cycleSpace W.graph ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,⟨⟨p,hp⟩,_⟩,rfl⟩
    exact hzero _ hw _ _ hp
  have hproj : cycleSpace W.graph ≤ cycleSpace G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c,⟨⟨p,hp⟩,_⟩,rfl⟩
    have hm := closed_space ((MultiStore.down_walk hw hp).mono hs)
    rwa [MultiStore.effect_project] at hm
  have hlow : cycleRank W.graph + 2 ≤ dimension H :=
    (Nat.add_le_add_right (dim_le hspace) 2).trans hd
  refine ⟨W,⟨used_support hr (by omega) hu',hspace.trans hV,.inl hlow⟩,
    ⟨MultiStore.stock_lift ..,MultiStore.stock_lift ..,?_,?_⟩,?_⟩
  · intro j hj
    have hv : cycleRank W.graph < j := (dim_le hproj).trans_lt hj
    rw [above,if_neg (not_le.mpr hv)]
  · rintro a b k ⟨v,hv,hk'⟩
    have ht := MultiStore.down_run hw hv
    have hx : ∀ f ∈ fs, (read f Z.start.stock).natAbs ≤ Q := fun _ hf => (hb _ hf).start
    have hy : ∀ f ∈ fs, (read f Z.finish.stock).natAbs ≤ Q :=
      fun _ hf => hb _ hf _ [] _ (List.append_nil _).symm h
    change Run _ (MultiStore.forget Q fs (Journey.atStock (MultiStore.lift Q Z.start fs) a))
      _ (MultiStore.forget Q fs (Journey.atStock (MultiStore.lift Q Z.finish fs) b)) at ht
    rw [forget_stock hx,forget_stock hy] at ht
    exact ⟨_,ht.mono hs,by rw [List.length_map]; exact hk'⟩
  · rw [above,if_neg (by omega)]

end VASS.Ordinary.Raw.Terminal.Outer
