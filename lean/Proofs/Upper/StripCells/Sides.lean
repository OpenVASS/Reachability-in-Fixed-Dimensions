import Proofs.Upper.PrivateStore.Theorem
import Proofs.Upper.Mixed.Budget

/-! Removing an active guard only happens when the guard and the
stored row have the same kernel on the common space. Their readings
therefore determine each other at any fixed original control. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

namespace Private

theorem reverse (hw : Responsive A.waiting H) (hi : i ∈ A.waiting)
    (hq : cycleSpace Q ≤ H) (hj : j ∈ rows A H i) : Plane.Parallel Q j i := by
  have ha := hw j (Finset.mem_sdiff.mp hj).1
  have hb := hw i hi
  have hs : wall H (Eliminate.unit i) ≤ wall H (Eliminate.unit j) := by
    intro z hz
    rw [mem_wall,unit_value] at hz ⊢
    refine ⟨hz.1,?_⟩
    by_contra hn
    exact (Finset.mem_sdiff.mp hj).2
      (mem_working.mpr ⟨(Finset.mem_sdiff.mp hj).1,z,⟨hz.1,fun k hk =>
        (Finset.mem_singleton.mp hk).symm ▸ hz.2⟩,hn⟩)
  have he := equal_space hs (by have := ha.dimension_eq; have := hb.dimension_eq; omega)
  intro z hz h
  have : z ∈ wall H (Eliminate.unit i) := by
    rw [he,mem_wall,unit_value]
    exact ⟨hq hz,h⟩
  simpa only [unit_value] using (mem_wall.mp this).2

theorem Covered.parallel (hc : Covered Q p) (hj : Plane.Parallel Q i j)
    (hu : Walk Q p u q) (hv : Walk Q p v q)
    (he : effect u i = effect v i) : effect u j = effect v j := by
  have hz := hj _ (hc.related hu hv).mem
    (by rw [Pi.sub_apply,liftRow,liftRow,he,sub_self])
  rw [Pi.sub_apply,sub_eq_zero,liftRow,liftRow] at hz
  exact_mod_cast hz

abbrev Seen (Q : List (Arc d)) (x : Config d) (i : Fin d) (B : ℕ) :=
  Point (⟨Q,[],x,x⟩ : Journey d) i B

theorem same_low (hc : Covered Q x.pc) (hx : x.stock i ≤ B)
    (hy : Seen Q x i B y) (hz : Seen Q x i B z)
    (hp : control B y.pc = control B z.pc)
    (hj : Plane.Parallel Q j i) (he : y.stock j = z.stock j) :
    y.pc = z.pc := by
  obtain ⟨u,hu,eu⟩ := Point.original hy hx
  obtain ⟨v,hv,ev⟩ := Point.original hz hx
  rw [← hp] at hv
  have ht := hc.parallel hj hu hv (by have := eu j; have := ev j; omega)
  have h : y.stock i = z.stock i := by have := eu i; have := ev i; omega
  exact Store.ext hp (by rw [Point.valid hy hx,Point.valid hz hx,h])

end Private
end VASS.Ordinary.Raw.Terminal.Outer
