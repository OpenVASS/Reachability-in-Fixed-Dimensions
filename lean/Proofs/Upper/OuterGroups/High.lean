import Proofs.Upper.OuterGroups.Blocks
import Proofs.Upper.OuterGroups.Low
import Proofs.Upper.OuterGroups.Route

/-! Store one row on a whole interval of aligned visits. Projection of
the single resulting visit works at new boundary stocks. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Chain Linear Linear.Ordered Linear.Grouping

variable {d l r L P M R E B U K X Y : ℕ} {F Z : Journey d}
  {A : Middle d} {T : Track d l} {I : Panel d l r} {H : Space d}
  {G w u v : List (Arc d)} {x y z : Config d} {f : Row d}
  {C : Finset (Stock d)} {S : Finset (Fin l)} {J V W : Finset (Fin d)}
  {s t : Chain d} {g : Fin l → Row d} {ρ : Fin l → Journey.Representatives d}

theorem store_piece (hf : Framed F H L) (h : Run F.graph x w y)
    (he : Level H U x.stock) (ha : Active H f) (hp : PriceBound f (minorSize d (P*P)))
    (hb : Store.InBox F.graph f (radius d P U B) x w)
    (hk : cost d L P U B ≤ K) :
    ∃ Z, Ready H K (.visit Z) ∧ (Chain.visit Z).Represents F.graph x y := by
  let D := input d L P U
  have hL : L ≤ D := by unfold D input; omega
  have hU : U ≤ D := by unfold D input; omega
  have hF := hf.enlarge hL
  have hsub : (support x w y).graph ⊆ F.graph :=
    fun _ ha => h.subset (List.mem_dedup.mp ha)
  have hbase : Framed (support x w y) H D := by
    refine ⟨used_support h hF.used.length hF.used.updates,
      (cycleSpace_mono hsub).trans hF.space,hF.small,?_⟩
    obtain ⟨r,hr,hm⟩ := he
    exact ⟨r,fun i => (hr i).trans (by exact_mod_cast hU),hm⟩
  obtain ⟨Z,hz,hh⟩ := frame_store _ f D _ hbase.used (box_on h hb)
  have ht : PriceBound f D := fun i => (hp i).trans (Nat.le_add_left ..)
  have hK : frameSize d D (radius d P U B) ≤ K :=
    (Nat.le_add_left ..).trans hk
  have hfr := (hh _ hbase ha ht).enlarge hK
  refine ⟨Z,⟨hfr.used,hfr.space.trans wall_le,.inr ⟨_,wall_le,ha.dimension_eq,hfr⟩⟩,
    hz.refines.first,hz.refines.last,?_,?_⟩
  · intro j hj
    have hs : cycleSpace Z.graph ≤ cycleSpace F.graph :=
      (hz.space _ (cycleSpace_mono hsub)).trans wall_le
    have he' : cycleRank Z.graph < j := (dim_le hs).trans_lt hj
    rw [above,if_neg (not_le.mpr he')]
  · intro a b k hv
    obtain ⟨v,hr,hl⟩ := hz.refines.project a b k hv
    exact ⟨_,hr.mono hsub,hl⟩

theorem band_visit (ht : T.Realizes F.graph x w y H P) (hf : Framed F H L)
    (hr : Journey.Route T.visit H ρ g C (P*P) U B)
    (hs : Groups H C (fun j => Journey.effects (T.visit j).graph) g S)
    {i a b : Fin l} (hi : i ∈ S) (hp : Journey.GroupProduct T.visit H ρ g (P*P) U B i)
    (hab : a ≤ b) (ha : a ∈ band H g i) (hb : b ∈ band H g i)
    (hk : cost d L P U B ≤ K) :
    ∃ Z, Ready H K (.visit Z) ∧
      (Chain.visit Z).Represents F.graph (T.visit a).start (T.visit b).finish := by
  obtain ⟨f,_,hbound,hwall,_,_,_,hstore⟩ := hp
  have hactive : Active H f := by
    obtain ⟨v,hv,hn⟩ := hr.active i
    refine ⟨v,hv,fun he => hn ?_⟩
    have hw : v ∈ wall H f := mem_wall.mpr ⟨hv,he⟩
    rw [hwall] at hw
    exact (mem_wall.mp hw).2
  have hbox (j : Fin l) (h₁ : a ≤ j) (h₂ : j ≤ b) :
      Store.InBox (T.visit j).graph f (radius d P U B) (T.visit j).start (T.visit j).word :=
    (hstore j ((hs.intervals i hi).out ha hb ⟨h₁,h₂⟩)).2.stored.box
  obtain ⟨v,hv,hb'⟩ := piece ht hab hbox
  have hl : Level H U (T.visit a).start.stock :=
    ⟨_,(hr.visits a).levels.bounded _,(hr.visits a).entry⟩
  exact store_piece hf hv hl hactive hbound hb' hk

end VASS.Ordinary.Raw.Terminal.Outer
