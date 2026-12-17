import Proofs.Upper.Mixed.Points

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem passage (hs : J.instanceOf.stronglyConnected) (hf : Paid J)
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
  apply Point.path hs hx hy hz hw ha
  · intro s t h
    have := copies_range hc.subset hl hv h i
    omega
  intro s t h j hj
  by_cases ha' : Live J.graph j
  · have := h₁ _ hj ha'
    have := h₂ _ hj ha'
    have := Point.valuation hs hx hy hz hw ha hj
    have := copies_range hc.subset hl hv h j
    omega
  have hi : Silent J.graph j := by by_contra hh;exact ha' (live_iff.mpr hh)
  obtain ⟨u,hu,eu⟩ := hy.original hx
  rw [h] at hw
  obtain ⟨_,hs',_⟩ := hw.cut
  have ht := (hf j hi).1 _ _ (hu.append hs')
  rw [effect_append,← add_assoc,← eu] at ht
  exact ht

theorem communicate (hs : J.instanceOf.stronglyConnected) (hf : Paid J)
    (hv : BoundUpdates J.graph L) (hx : J.start.stock i ≤ K)
    (hy : Point J i K y) (hz : Point J i K z)
    (h₁ : High J.graph i (M*L) y) (h₂ : High J.graph i (M*L) z)
    (hb : y.stock i ≤ B) (hd : z.stock i ≤ B) (hk : B+M*L ≤ K)
    (hp : control K y.pc = control K z.pc)
    (hm : Moves J.graph (control K y.pc) i N M) (he : y.stock i % N = z.stock i % N) :
    SameComponent (trim J.graph J.start i K) y.pc z.pc :=
  ⟨passage hs hf hv hx hy hz h₁ h₂ hb hd hk hp hm he,
    passage hs hf hv hx hz hy h₂ h₁ hd hb hk hp.symm (hp ▸ hm) he.symm⟩

end VASS.Ordinary.Raw.Exchange
