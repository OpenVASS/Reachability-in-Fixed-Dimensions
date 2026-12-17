import Proofs.Upper.PrivateSites.Lift

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

namespace Private

theorem between {z' : Config d} (hx : Run G y (w.take a) x) (hy : Run G y (w.take b) z')
    (ha : a ≤ b) : ∃ u, w.take b = w.take a ++ u ∧ Run G x u z' := by
  have hs : w.take a <+: w.take b := by
    simpa only [List.take_take,min_eq_left ha] using List.take_prefix a (w.take b)
  obtain ⟨u,h⟩ := hs
  rw [← h] at hy
  exact ⟨u,h.symm,hy.cut_unique hx⟩

theorem offer {m : Stock d} (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hx : Run G A.start (A.word.take a) x) (hz : Run G A.start (A.word.take b) z)
    (hf : F ⊆ A.waiting)
    (hb : WithReturns G A.waiting A.start.pc (marking A.start) (A.word.take b) F B)
    (he : (MultiStore.lift B x (units F)).pc = (MultiStore.lift B z (units F)).pc)
    (ha : a ≤ k) (hk : k ≤ b) (ho : OfferedAt G A k m) :
    Committed G A.waiting F z.pc (marking z) (visitCap d (storedSize d L B) L) m := by
  obtain ⟨y,hy,hy'⟩ := ho
  obtain ⟨u,hu,hx'⟩ := between hx hy ha
  obtain ⟨v,hv',hz'⟩ := between hy hz hk
  have hc := hb.2 _ _ _ hv' hy.walk
  have hm : marking A.start + effect (A.word.take k) = marking y :=
    funext fun i => (hy.effect_eq i).symm
  rw [hm] at hc
  have hd := hb.1
  rw [hv',hu,List.append_assoc] at hd
  apply Conic.trans hy'
  rintro _ ⟨g,hg,rfl⟩
  exact commit hl hv hf hx' hz' (Placement.next hd hx) he hg (hc g hg)

noncomputable def guardAt (G : List (Arc d)) (A : Chunk d) (T k : ℕ) :=
  Unraised G A.waiting A.start.pc (marking A.start) T (A.word.take k)

theorem stop {m : Stock d} (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hz : Run G A.start (A.word.take b) z)
    (ho : Committed G A.waiting (guardAt G A T b) z.pc (marking z)
      (visitCap d (storedSize d L B) L) m) :
    PermitsMove G A (routeCap d L B) T b m := by
  have hL : L ≤ routeCap d L B := (Nat.le_add_right _ _).trans (Nat.le_add_right ..)
  let Y : Site d := ⟨G,A.waiting,z.pc,marking z,m,guardAt G A T b⟩
  refine ⟨Y,⟨⟨hl.trans hL,fun _ h i => (hv _ h i).trans hL,fun _ _ => Int.natCast_nonneg _,
    .inr ⟨Unraised.inside,ho.enlarge (Nat.le_add_left ..)⟩⟩,
    List.Subset.refl _,rfl,⟨z,hz,rfl,rfl⟩,?_⟩,rfl⟩
  intro i hi
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  exact Classical.byContradiction fun h => hn (Unraised.mem.mpr ⟨hi,h⟩)

end Private
end VASS.Ordinary.Raw.Terminal
