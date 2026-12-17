import Proofs.Upper.StripCells.Weak

/-! Dichotomy on one interval. Only the endpoints in the original
graph need to belong to one strongly connected component. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

namespace Private

theorem signs (h : BothSigns (Slot.inside Q p) i) (he : SameComponent Q p q) :
    BothSigns (Slot.inside Q q) i := by
  have hs : Slot.inside Q p ⊆ Slot.inside Q q := by
    intro e ha
    obtain ⟨hm,hl,hr⟩ := Slot.inside_mem.mp ha
    exact Slot.inside_mem.mpr ⟨hm,he.symm.trans hl,he.symm.trans hr⟩
  have hh {u} (hu : SimpleCycle (Slot.inside Q p) u) : SimpleCycle (Slot.inside Q q) u := by
    obtain ⟨⟨r,hw⟩,h⟩ := hu
    exact ⟨⟨r,hw.mono hs⟩,h⟩
  obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := h
  exact ⟨⟨u,hh hu,eu⟩,⟨v,hh hv,ev⟩⟩

theorem split (hc : Covered Q x.pc) (hx : x.stock i ≤ B)
    (hd : ∀ j ∈ D, Plane.Parallel Q i j) (hr : ∀ j ∈ D, Plane.Parallel Q j i)
    (hv : BoundUpdates Q L) (hdim : d ≤ L) (hl : Q.length ≤ L)
    (hk : T + radius L*L ≤ B)
    (hy : Seen Q x i B y) (hw : Run (strip Q x D i B) y w z)
    (hb : Limited (strip Q x D i B) y w i T)
    (ht : ComponentRoute (strip Q x D i B) y w z js bs)
    (hp : ReachControl Q (control B z.pc) (control B y.pc)) :
    (∀ J ∈ js, J.graph.length ≤ L) ∨ js.length ≤ Exchange.count L := by
  by_cases hi : BothSigns (Slot.inside Q (control B y.pc)) i
  · right
    apply bridge_count hc hx hd hr hv hdim hl hk hy hw hb ht
    intro e he
    obtain ⟨u,v,_,hu,hv'⟩ := hw.walk.at_source (ht.itinerary.bridges he)
    have h : SameComponent Q (control B y.pc) (control B e.src) :=
      ⟨down strip_sub ⟨_,hu⟩,
        (down strip_sub ⟨_,Walk.cons (ht.bridges he) hv'⟩).trans hp⟩
    exact Support.local_moves hl hv (signs hi h)
  left
  intro J hj
  obtain ⟨h₁,h₂⟩ := on_route ht.itinerary ht.slots ht.bridges hj
  have h : SameComponent Q (control B y.pc) (control B J.start.pc) :=
    ⟨down strip_sub h₁,(down strip_sub h₂).trans hp⟩
  exact (small strip_sub (ht.slots _ hj) h hi).trans hl

end Private
end VASS.Ordinary.Raw.Terminal.Outer
