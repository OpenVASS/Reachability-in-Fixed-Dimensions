import Proofs.Upper.SupportedMixed.Paths
import Proofs.Upper.Mixed.Names

/-! Extend the forward and backward communication argument to an
arbitrary visited support. At an interior point only moves at the
current control are needed. On the boundary the reading suffices. -/

namespace VASS.Ordinary.Raw.Terminal.Support

open Plane Store Exchange Linear Linear.Ordered
variable {d p q r b t L M N T B Q K n m E : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem Supported.valuation (hs : Supported J) (hx : J.start.stock i ≤ K)
    (hy : Point J i K y) (hz : Point J i K z)
    (hw : Walk J.graph (control K y.pc) w (control K z.pc))
    (he : (y.stock i : ℤ) + effect w i = z.stock i) (hj : Plane.Parallel J.graph i j) :
    (y.stock j : ℤ) + effect w j = z.stock j := by
  obtain ⟨u,hu,eu⟩ := hy.original hx
  obtain ⟨v,hv,ev⟩ := hz.original hx
  have hn : effect (u ++ w) i = effect v i := by
    rw [effect_append];have := eu i;have := ev i;omega
  have ht := hs.parallel hj (hu.append hw) hv hn
  rw [effect_append] at ht
  rw [eu,ev,add_assoc,ht]

theorem Supported.path (hs : Supported J) (hx : J.start.stock i ≤ K)
    (hy : Point J i K y) (hz : Point J i K z)
    (hw : Walk J.graph (control K y.pc) w (control K z.pc))
    (he : (y.stock i : ℤ) + effect w i = z.stock i)
    (hb : ∀ s t, w = s ++ t → ((y.stock i : ℤ) + effect s i).natAbs ≤ K)
    (hl : ∀ s t, w = s ++ t → ∀ j, Plane.Parallel J.graph i j →
      0 ≤ (y.stock j : ℤ) + effect s j) :
    ReachControl (trim J.graph J.start i K) y.pc z.pc := by
  obtain ⟨u,hu,eu⟩ := lift_walk hw _ hb
  rw [he,← hy.valid hx,← hz.valid hx,pack_back,pack_back] at hu
  obtain ⟨v,hv⟩ := hy
  refine ⟨_,restrict_walk hu (hs.upgrade hx hv.walk hu ?_)⟩
  rintro a b rfl j hj
  have h := hl (a.map (project K)) (b.map (project K)) (by rw [← List.map_append,eu]) j hj
  rw [projection,hv.effect_eq] at h
  exact h

theorem passage (hs : Supported J)
    (hv : BoundUpdates J.graph L) (hx : J.start.stock i ≤ K)
    (hy : Point J i K y) (hz : Point J i K z)
    (h₁ : High J.graph i (M*L) y) (h₂ : High J.graph i (M*L) z)
    (hb : y.stock i ≤ B) (hd : z.stock i ≤ B) (hk : B+M*L ≤ K)
    (hp : control K y.pc = control K z.pc)
    (hm : Moves J.graph (control K y.pc) i N M) (he : y.stock i % N = z.stock i % N) :
    ReachControl (trim J.graph J.start i K) y.pc z.pc := by
  obtain ⟨c,n,hc,hl,ha⟩ := hm.align he
  have hw : Walk J.graph (control K y.pc) (copies c n) (control K z.pc) := by
    rw [← hp];exact hc.copies n
  apply Supported.path hs hx hy hz hw ha
  · intro s t h
    have := copies_range hc.subset hl hv h i
    omega
  intro s t h j hj
  by_cases ha' : Live J.graph j
  · have := h₁ _ hj ha'
    have := h₂ _ hj ha'
    have := Supported.valuation hs hx hy hz hw ha hj
    have := copies_range hc.subset hl hv h j
    omega
  have hi : Silent J.graph j := by by_contra hh;exact ha' (live_iff.mpr hh)
  obtain ⟨u,hu,eu⟩ := hy.original hx
  rw [h] at hw
  obtain ⟨_,hs',_⟩ := hw.cut
  have ht := Line.supported_floor hs.run hs.covered hi _ _ (hu.append hs')
  rw [effect_append,← add_assoc,← eu] at ht
  exact ht

theorem communicate (hs : Supported J)
    (hv : BoundUpdates J.graph L) (hx : J.start.stock i ≤ K)
    (hy : Point J i K y) (hz : Point J i K z)
    (h₁ : High J.graph i (M*L) y) (h₂ : High J.graph i (M*L) z)
    (hb : y.stock i ≤ B) (hd : z.stock i ≤ B) (hk : B+M*L ≤ K)
    (hp : control K y.pc = control K z.pc)
    (hm : Moves J.graph (control K y.pc) i N M) (he : y.stock i % N = z.stock i % N) :
    SameComponent (trim J.graph J.start i K) y.pc z.pc :=
  ⟨passage hs hv hx hy hz h₁ h₂ hb hd hk hp hm he,
    passage hs hv hx hz hy h₂ h₁ hd hb hk hp.symm (hp ▸ hm) he.symm⟩

theorem same (hs : Supported J)
    (hv : BoundUpdates J.graph L) (hx : J.start.stock i ≤ K)
    (hy : Point J i K y) (hz : Point J i K z)
    (hb : y.stock i ≤ B) (hd : z.stock i ≤ B) (hk : B+M*L ≤ K)
    (hp : control K y.pc = control K z.pc) {a : Name d (M*L) M}
    (h₁ : Named J.graph i K (M*L) M y a) (h₂ : Named J.graph i K (M*L) M z a) :
    SameComponent (trim J.graph J.start i K) y.pc z.pc := by
  rcases a with ⟨j,v⟩|⟨n,v⟩
  · obtain ⟨hj,hj',hv⟩ := h₁
    have h : y.stock j = z.stock j := hv.trans h₂.2.2.symm
    obtain ⟨u,hu,eu⟩ := hy.original hx
    obtain ⟨w,hw,ew⟩ := hz.original hx
    rw [← hp] at hw
    have hf : effect u i = effect w i := by
      by_cases hi : Live J.graph i
      · exact hs.parallel (hj.flip hi hj') hu hw (by have := eu j; have := ew j; omega)
      exact (hs.related hu hw).same _ (by by_contra hh; exact hi (live_iff.mpr hh))
    have he : y.stock i = z.stock i := by have := eu i; have := ew i; omega
    have e : y.pc = z.pc := Store.ext hp (by rw [hy.valid hx,hz.valid hx,he])
    rw [e]
    exact .self _ _
  · exact communicate hs hv hx hy hz h₁.1 h₂.1 hb hd hk hp h₁.2.1 (h₁.2.2.trans h₂.2.2.symm)

end VASS.Ordinary.Raw.Terminal.Support
