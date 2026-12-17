import Proofs.Upper.Mixed.Cross

/-! Two kinds of names for visits. Near the boundary record a
nonconstant parallel row and its small reading. Else record the
stride available at the original control and the residue. -/

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

abbrev Name (d D M : ℕ) := (Fin d × Fin D) ⊕ (Fin (M+1) × Fin M)

def Named (G : List (Arc d)) (i : Fin d) (K D M : ℕ) (y : Config d) :
    Name d D M → Prop
  | .inl (j,v) => Plane.Parallel G i j ∧ Live G j ∧ y.stock j = v.val
  | .inr (n,v) => High G i D y ∧ Moves G (control K y.pc) i n.val M ∧
      y.stock i % n.val = v.val

theorem name (hs : J.instanceOf.stronglyConnected) (hl : J.graph.length ≤ L)
    (hv : BoundUpdates J.graph L) (hi : BothSigns J.graph i)
    (hc : J.instanceOf.control (control K y.pc)) (D : ℕ) :
    ∃ a, Named J.graph i K D (radius L) y a := by
  by_cases hy : High J.graph i D y
  · obtain ⟨N,h⟩ := moves hs hc hl hv hi
    exact ⟨.inr (⟨N,Nat.lt_succ_of_le h.size⟩,⟨_,lt_of_lt_of_le (Nat.mod_lt _ h.pos) h.size⟩),
      hy,h,rfl⟩
  unfold High at hy
  push Not at hy
  obtain ⟨j,hj,h,h'⟩ := hy
  exact ⟨.inl (j,⟨_,h'⟩),hj,h,rfl⟩

theorem live (h : BothSigns G i) : Live G i := by
  obtain ⟨u,hu,he⟩ := h.1
  exact ⟨u,hu,he.ne'⟩

theorem Named.same (hs : J.instanceOf.stronglyConnected) (hf : Paid J)
    (hv : BoundUpdates J.graph L) (hi : BothSigns J.graph i) (hx : J.start.stock i ≤ K)
    (hy : Point J i K y) (hz : Point J i K z)
    (hb : y.stock i ≤ B) (hd : z.stock i ≤ B) (hk : B+M*L ≤ K)
    (hp : control K y.pc = control K z.pc) {a : Name d (M*L) M}
    (h₁ : Named J.graph i K (M*L) M y a) (h₂ : Named J.graph i K (M*L) M z a) :
    SameComponent (trim J.graph J.start i K) y.pc z.pc := by
  rcases a with ⟨j,v⟩|⟨n,v⟩
  · obtain ⟨hj,hj',hv⟩ := h₁
    have h : y.stock j = z.stock j := hv.trans h₂.2.2.symm
    have he : y.stock i = z.stock i :=
      (hj.flip (live hi) hj').agree (y := forget K y) (z := forget K z) (hy.located hs hx) (hz.located hs hx) hp h
    have e : y.pc = z.pc := Store.ext hp (by rw [hy.valid hx,hz.valid hx,he])
    rw [e];exact .self _ _
  · exact communicate hs hf hv hx hy hz h₁.1 h₂.1 hb hd hk hp h₁.2.1 (h₁.2.2.trans h₂.2.2.symm)

end VASS.Ordinary.Raw.Exchange
