import Proofs.Upper.PrivateStore.Projection

/-! A row not raised by the test stays below the test height inside
every legal private return. Each return lifts to the same stored
control, with no need to repeat the designated walk. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

namespace Private

theorem bounded_return (hr : Run G x u y)
    (hf : i ∈ Unraised G W x.pc (marking x) T u)
    (ho : Return G W W (marking y) y.pc g) (hT : T ≤ B) :
    ∀ a b, g = a ++ b → ((y.stock i : ℤ) + effect a i).natAbs ≤ B := by
  have hm : marking x + effect u = marking y := funext fun j => (hr.effect_eq j).symm
  have ho' : Return G W W (marking x + effect u) y.pc g := hm.symm ▸ ho
  have hf' : i ∈ Unraised G W x.pc (marking x) T (u++g) := by
    rw [Unraised.same hr.walk ho']; exact hf
  intro a b he
  have hl := ho.legal a b he i (Unraised.inside hf)
  have hu := Unraised.bounded (u++a) b (by rw [he,List.append_assoc]) i hf'
  rw [effect_append,← add_assoc] at hu
  unfold marking at hl hu
  have := hr.effect_eq i
  omega

theorem Covered.replay (hc : Covered Q x.pc) (hx : x.stock i ≤ B)
    (hj : ∀ j ∈ D, Plane.Parallel Q i j) (hd : D ⊆ W) (hi : i ∈ W)
    (hy : Run (strip Q x D i B) (up i B x) u y)
    (hg : Return Q W W (marking y) (control B y.pc) g)
    (hb : ∀ a b, g = a ++ b → ((y.stock i : ℤ) + effect a i).natAbs ≤ B) :
    ∃ v, Return (strip Q x D i B) W W (marking y) y.pc v ∧ effect v = effect g := by
  have ht : Store.Valid (Eliminate.unit i) B (up i B x) :=
    value_pack _ (by simpa using hx)
  have hv : value B y.pc = y.stock i := by
    simpa only [Store.Valid,Eliminate.read_unit] using
      (Store.backward (hy.mono strip_sub) ht).1
  obtain ⟨v,hw,he⟩ := lift_walk hg.trace _ hb
  rw [hg.zero i hi,add_zero,← hv,pack_back] at hw
  have heq : effect v = effect g := he ▸ (projection B v).symm
  have hl : Legal W (marking y) v := by
    apply (relabel_legal (f := control B)).mp
    rw [show v.map (Travel.relabel (control B)) = g from he]
    exact hg.legal
  have hs : v ⊆ strip Q x D i B := by
    apply hc.accept hx hj (hy.mono strip_sub).walk hw
    intro a b e j h
    have h' := hy.effect_eq j
    change (y.stock j : ℤ) = x.stock j + effect u j at h'
    rw [← h']
    exact hl a b e j (hd h)
  exact ⟨v,⟨Exchange.restrict_walk hw hs,hl,fun j hj => by rw [heq]; exact hg.zero j hj⟩,heq⟩

theorem Covered.offers (hc : Covered Q A.start.pc) (hx : A.start.stock i ≤ B)
    (hj : ∀ j ∈ D, Plane.Parallel Q i j) (hd : D ⊆ A.waiting)
    (hr : RouteSupport G A.start.pc (A.word.take n) Q)
    (hf : i ∈ Unraised G A.waiting A.start.pc (marking A.start) T (A.word.take n))
    (hT : T ≤ B)
    (h : Prefix G A (strip Q A.start D i B) C (control B) n)
    (hs : C.start = up i B A.start)
    (hw : Run (strip Q A.start D i B) C.start C.word C.finish) :
    ∀ k ≤ n, ∀ z, OfferedAt G A k z → OfferedAt (strip Q A.start D i B) C k z := by
  rintro k hk z ⟨l,hl,ho⟩
  obtain ⟨y,hy⟩ := CutStock.state hw k
  obtain rfl := hl.unique (h.state hk hy)
  refine ⟨y,hy,?_⟩
  rw [h.waits]
  apply Conic.mono ho
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨v,hv⟩ : A.word.take k <+: A.word.take n := by
    simpa only [List.take_take,min_eq_left hk] using List.take_prefix k (A.word.take n)
  have hsub := hr.loops _ _ _ hv.symm hl.walk _ hg.trace
  have hf' := Unraised.earlier v (show i ∈
    Unraised G A.waiting A.start.pc (marking A.start) T (A.word.take k ++ v) by rwa [hv])
  have hb := bounded_return hl hf' hg hT
  rw [hs] at hy
  obtain ⟨w,h',he⟩ := hc.replay hx hj hd (Unraised.inside hf) hy
    ⟨Exchange.restrict_walk hg.trace hsub,hg.legal,hg.zero⟩ hb
  exact ⟨w,h',congrArg liftRow he⟩

end Private
end VASS.Ordinary.Raw.Terminal.Outer
