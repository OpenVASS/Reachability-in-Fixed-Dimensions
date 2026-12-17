import Statements.FrameDrop
import Proofs.Upper.FrameStore.Theorem
import Proofs.Upper.Potential.Theorem
import Proofs.Upper.Visits.Fits
import Proofs.Upper.Geometry.Mixed

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d l r n b s p q L M E B D X N : ℕ} {G w u v : List (Arc d)}
  {F Z W : Journey d} {f : Row d} {J : Finset (Fin d)} {H : Space d}


theorem Used.offsets (h : Used F L) (hv : BoundUpdates F.graph M) :
    ∃ c, Offsets F.graph F.start c (F.graph.length*M) :=
  h.coverage.elim (fun hs => Offsets.exists_offsets h.run hs hv) (fun ht => ht M hv)

theorem Framed.levels (h : Framed F H L) : F.OnLevels H (L+L*L) := by
  obtain ⟨c,hc⟩ := h.used.offsets h.used.updates
  obtain ⟨r,hr,_,hu⟩ := hc.levels h.space h.level
  intro u v y _ hy
  refine ⟨r y.pc,fun i => (hr.bounded _ i).trans ?_,hu _ _ hy⟩
  exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right L h.used.length) L

namespace Framed

theorem coordinate (hp : Positive H) (hn : ¬Positive (wall H f)) :
    (Above H f ∨ Below H f) ∧ ∃ i, Vanishes H f i ∧ Active (wall H f) (Eliminate.unit i) := by
  have hf : Above H f ∨ Below H f := by
    by_contra! h
    have ha := h.1
    have hb := h.2
    unfold Above at ha
    unfold Below at hb
    push Not at ha hb
    exact hn (Mixed.positive ⟨ha,hb⟩ hp)
  have hz := zero_face H f hf
  refine ⟨hf,?_⟩
  by_contra! h
  have he : faceSpace H f = wall H f := by
    apply le_antisymm face_le
    intro v hv
    refine (hz.2 v).mpr ⟨wall_le hv,fun i hi => ?_⟩
    by_contra he
    exact h i hi ⟨v,hv,by change evaluate (Visits.unitRow i) v ≠ 0; rwa [Visits.eval_unit]⟩
  exact hn (he ▸ hz.1)

def nextBox (d L B : ℕ) := faceSize d d (minorSize d L) (L+L*L) B

theorem second (hF : Framed F H L) (hp : Positive H) (hn : ¬Positive (wall H f))
    (hprice : PriceBound f B) (hbox : Store.InBox F.graph f B F.start F.word) :
    ∃ i, Active (wall H f) (Eliminate.unit i) ∧ Limited F.graph F.start F.word i (nextBox d L B) := by
  obtain ⟨hf,i,hv,ha⟩ := coordinate hp hn
  exact ⟨i,ha,fun u v y he hu => generated_face H f L _ B y.stock hF.small hf hprice
    (hF.levels u v y he hu) (hbox u v y he hu) i hv⟩

end Framed

theorem StoredRoute.localBound (h : StoredRoute Z F f B M) (hu : Used F L)
    (hf : CycleNonnegative F.graph f) : LocalBound Z L :=
  ⟨fun _ ha i => hu.updates _ (Store.edge_facts (h.graph ha)).1 i,
    fun _ hs _ g => (g.embed_sub (hs.trans h.graph) hf).2.2.1.trans hu.length⟩

theorem StoredRoute.limited {i : Fin d} (h : StoredRoute Z F f B M)
    (hx' : (read f F.start.stock).natAbs ≤ B)
    (hl : Limited F.graph F.start F.word i L) :
    Store.InBox Z.graph (Eliminate.unit i) L Z.start Z.word := by
  intro u v y he hr
  have hh : Run F.graph (Store.forget B Z.start) (u.map (Store.project B)) (Store.forget B y) :=
    MultiStore.down_run (G := F.graph) (fs := [f]) (B := B) h.graph hr
  have hp := h.path.symm
  rw [he,List.map_append] at hp
  have hx : Store.forget B Z.start = F.start := by
    rw [h.start]
    exact Store.forget_lift hx'
  rw [hx] at hh
  rw [Eliminate.read_unit,Int.natAbs_natCast]
  exact hl _ _ (Store.forget B y) hp hh

end VASS.Ordinary.Raw.Terminal
