import Proofs.Upper.StripCells.Sides

/-! A bounded positive and negative exchange move at the projected
control suffices for communication between interior configurations.
The margin on the store is independent of the test height. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

namespace Private

def Interior (D : Finset (Fin d)) (k : ℕ) (y : Config d) :=
  ∀ j ∈ D, k ≤ y.stock j

theorem passage (hc : Covered Q x.pc) (hx : x.stock i ≤ B)
    (hd : ∀ j ∈ D, Plane.Parallel Q i j)
    (hv : BoundUpdates Q L)
    (hy : Seen Q x i B y) (hz : Seen Q x i B z)
    (h₁ : Interior D (M*L) y) (h₂ : Interior D (M*L) z)
    (hb : y.stock i ≤ T) (ht : z.stock i ≤ T) (hk : T + M*L ≤ B)
    (hp : control B y.pc = control B z.pc)
    (hm : Moves Q (control B y.pc) i N M) (he : y.stock i % N = z.stock i % N) :
    ReachControl (strip Q x D i B) y.pc z.pc := by
  obtain ⟨c,n,hg,hl,ha⟩ := hm.align he
  have hw : Walk Q (control B y.pc) (copies c n) (control B z.pc) := by
    rw [← hp];exact hg.copies n
  have hbox : ∀ s t, copies c n = s ++ t → ((y.stock i : ℤ) + effect s i).natAbs ≤ B := by
    intro s t h
    have := copies_range hg.subset hl hv h i
    omega
  have hfloor : ∀ s t, copies c n = s ++ t → ∀ j ∈ D, 0 ≤ (y.stock j : ℤ) + effect s j := by
    obtain ⟨u,hu,eu⟩ := Point.original hy hx
    obtain ⟨v,hv',ev⟩ := Point.original hz hx
    intro s t h j hj
    have heq := hc.parallel (hd j hj) (hu.append hw) hv'
      (by rw [effect_append];have := eu i; have := ev i; omega)
    rw [effect_append] at heq
    have := h₁ j hj
    have := h₂ j hj
    have := eu j
    have := ev j
    have := copies_range hg.subset hl hv h j
    omega
  obtain ⟨u,hu,eu⟩ := lift_walk hw _ hbox
  rw [ha,← Point.valid hy hx,← Point.valid hz hx,pack_back,pack_back] at hu
  obtain ⟨v,hv'⟩ := hy
  refine ⟨_,Exchange.restrict_walk hu (hc.accept hx hd hv'.walk hu ?_)⟩
  rintro a b rfl j hj
  have h := hfloor (a.map (Store.project B)) (b.map (Store.project B))
    (by rw [← List.map_append,eu]) j hj
  rw [projection,hv'.effect_eq] at h
  exact h

def Key (Q : List (Arc d)) (D : Finset (Fin d)) (i : Fin d) (B L M : ℕ) (y : Config d) :
    Name d (M*L) M → Prop
  | .inl (j,v) => j ∈ D ∧ y.stock j = v.val
  | .inr (n,v) => Interior D (M*L) y ∧ Moves Q (control B y.pc) i n.val M ∧
      y.stock i % n.val = v.val

theorem key (h : ∃ N, Moves Q (control B y.pc) i N M) (L : ℕ) (D : Finset (Fin d)) :
    ∃ a, Key Q D i B L M y a := by
  by_cases hy : Interior D (M*L) y
  · obtain ⟨N,hm⟩ := h
    exact ⟨.inr (⟨N,Nat.lt_succ_of_le hm.size⟩,
      ⟨_,lt_of_lt_of_le (Nat.mod_lt _ hm.pos) hm.size⟩),hy,hm,rfl⟩
  unfold Interior at hy
  push Not at hy
  obtain ⟨j,hj,hj'⟩ := hy
  exact ⟨.inl (j,⟨_,hj'⟩),hj,rfl⟩

theorem same (hc : Covered Q x.pc) (hx : x.stock i ≤ B)
    (hd : ∀ j ∈ D, Plane.Parallel Q i j) (hr : ∀ j ∈ D, Plane.Parallel Q j i)
    (hv : BoundUpdates Q L)
    (hy : Seen Q x i B y) (hz : Seen Q x i B z)
    (hb : y.stock i ≤ T) (ht : z.stock i ≤ T) (hk : T + M*L ≤ B)
    (hp : control B y.pc = control B z.pc) {a : Name d (M*L) M}
    (h₁ : Key Q D i B L M y a) (h₂ : Key Q D i B L M z a) :
    SameComponent (strip Q x D i B) y.pc z.pc := by
  rcases a with ⟨j,v⟩|⟨n,v⟩
  · obtain ⟨hj,he⟩ := h₁
    have h := same_low hc hx hy hz hp (hr j hj) (he.trans h₂.2.symm)
    rw [h]
    exact .self _ _
  obtain ⟨h₁,hm,he⟩ := h₁
  obtain ⟨h₂,hm',he'⟩ := h₂
  exact ⟨passage hc hx hd hv hy hz h₁ h₂ hb ht hk hp hm (he.trans he'.symm),
    passage hc hx hd hv hz hy h₂ h₁ ht hb hk hp.symm hm' (he'.trans he.symm)⟩

end Private
end VASS.Ordinary.Raw.Terminal.Outer
