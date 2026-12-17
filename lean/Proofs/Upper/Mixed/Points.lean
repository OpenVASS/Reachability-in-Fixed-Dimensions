import Proofs.Upper.Mixed.Guard
import Proofs.Upper.Mixed.Repeat

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

/-- Points use product controls and physical markings. -/
def Point (J : Journey d) (i : Fin d) (K : ℕ) (y : Config d) :=
  ∃ u, Run (box J.graph i K) (up i K J.start) u y

def High (G : List (Arc d)) (i : Fin d) (D : ℕ) (y : Config d) :=
  ∀ j, Plane.Parallel G i j → Live G j → D ≤ y.stock j

theorem principal (hx : J.start.stock i ≤ K) :
    control K (up i K J.start).pc = J.start.pc :=
  control_pack _ (by simpa using hx)

theorem Point.valid (hy : Point J i K y) (hx : J.start.stock i ≤ K) :
    value K y.pc = y.stock i := by
  obtain ⟨u,hu⟩ := hy
  have ht : Valid (Eliminate.unit i) K (up i K J.start) :=
    value_pack _ (by simpa using hx)
  simpa only [Valid,Eliminate.read_unit] using (Store.backward hu ht).1

theorem Point.original (hy : Point J i K y) (hx : J.start.stock i ≤ K) :
    ∃ u, Walk J.graph J.start.pc u (control K y.pc) ∧
      ∀ j, (y.stock j : ℤ) = J.start.stock j + effect u j := by
  obtain ⟨u,hu⟩ := hy
  have h := project_walk (List.Subset.refl _) hu.walk
  rw [principal hx] at h
  exact ⟨_,h,fun j => by rw [projection];exact hu.effect_eq j⟩

theorem Point.valuation (hs : J.instanceOf.stronglyConnected) (hx : J.start.stock i ≤ K)
    (hy : Point J i K y) (hz : Point J i K z)
    (hw : Walk J.graph (control K y.pc) w (control K z.pc))
    (he : (y.stock i : ℤ) + effect w i = z.stock i) (hj : Plane.Parallel J.graph i j) :
    (y.stock j : ℤ) + effect w j = z.stock j := by
  obtain ⟨u,hu,eu⟩ := hy.original hx
  obtain ⟨v,hv,ev⟩ := hz.original hx
  have hr := return_to hs (p := J.start.pc) (.inl rfl) hv
  have hn : effect (u ++ w) i = effect v i := by
    rw [effect_append];have := eu i;have := ev i;omega
  have ht := parallel_paths hj hr (hu.append hw) hv hn
  rw [effect_append] at ht
  rw [eu,ev,add_assoc,ht]

theorem Point.located (hs : J.instanceOf.stronglyConnected) (hx : J.start.stock i ≤ K)
    (hy : Point J i K y) : Located J.graph J.start (forget K y) := by
  obtain ⟨u,hu⟩ := hy
  have ht : Valid (Eliminate.unit i) K (up i K J.start) :=
    value_pack _ (by simpa using hx)
  have h := (Store.backward hu ht).2.1
  have he : forget K (up i K J.start) = J.start :=
    forget_lift (x := J.start) (f := Eliminate.unit i) (by simpa using hx)
  rw [he] at h
  exact ⟨⟨_,h⟩,return_to hs (p := J.start.pc) (.inl rfl) h.walk⟩

theorem restrict_walk (hw : Walk G p w q) (h : w ⊆ H) : Walk H p w q := by
  induction hw with
  | nil => exact .nil _
  | cons _ _ ih => exact .cons (List.cons_subset.mp h).1 (ih (List.cons_subset.mp h).2)

theorem Point.path (hs : J.instanceOf.stronglyConnected) (hx : J.start.stock i ≤ K)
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
  refine ⟨_,restrict_walk hu (upgrade hs hx hv.walk hu ?_)⟩
  rintro a b rfl j hj
  have h := hl (a.map (project K)) (b.map (project K)) (by rw [← List.map_append,eu]) j hj
  rw [projection,hv.effect_eq] at h
  exact h

end VASS.Ordinary.Raw.Exchange
