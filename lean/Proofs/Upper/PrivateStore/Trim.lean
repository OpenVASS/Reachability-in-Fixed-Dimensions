import Proofs.Upper.PrivateStore.Support

/-! The store guards exactly the waiting rows that disappear on
restriction to the new space. A private return is allowed to leave
other physical rows negative, so those rows cannot trim the graph. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

namespace Private

def Safe (G : List (Arc d)) (x : Config d) (W : Finset (Fin d)) (i : Fin d) (B p : ℕ) :=
  ∀ w, Walk (Exchange.box G i B) (up i B x).pc w p →
    ∀ j ∈ W, 0 ≤ (x.stock j : ℤ) + effect w j

noncomputable def strip (G : List (Arc d)) (x : Config d) (W : Finset (Fin d)) (i : Fin d) (B : ℕ) :
    List (Arc d) := by
  classical
  exact (Exchange.box G i B).filter fun e => decide (Safe G x W i B e.dst)

theorem mem_strip {e : Arc d} :
    e ∈ strip G x W i B ↔ e ∈ Exchange.box G i B ∧ Safe G x W i B e.dst := by
  classical
  simp [strip]

theorem strip_sub : strip G x W i B ⊆ Exchange.box G i B :=
  fun _ h => (mem_strip.mp h).1

theorem strip_size :
    (strip G x W i B).length ≤ G.length * width B :=
  (List.length_filter_le ..).trans (Store.length_bound ..)

theorem strip_map : ExactMap G (strip G x W i B) (control B) {i} := by
  refine ⟨fun _ h => (edge_facts (strip_sub h)).1,?_⟩
  intro p w hw j hj
  obtain rfl := Finset.mem_singleton.mp hj
  simpa [cost] using cycle_zero strip_sub hw

theorem strip_floor (hj : j ∈ W) : Floor (strip G x W i B) (up i B x) j := by
  intro q w h
  induction w using List.reverseRecOn generalizing q with
  | nil => simp
  | append_singleton w a _ =>
    obtain ⟨_,_,ha⟩ := h.cut
    obtain ⟨_,he,hg⟩ := Walk.cons_iff.mp ha
    have heq : a.dst = q := List.mem_singleton.mp hg.start
    rw [← heq] at h
    exact (mem_strip.mp he).2 _ (h.mono strip_sub) j hj

theorem strip_inactive (h : ∀ j ∈ W, Plane.Parallel G i j) :
    InactiveRows (strip G x W i B) (up i B x) W := by
  refine ⟨fun _ hj => strip_floor hj,?_⟩
  intro j hj v hv
  have e := strip_map.space (le_refl (cycleSpace G)) hv
  exact h j hj v e.1 (e.2 _ (Finset.mem_singleton_self i))

theorem Covered.equal (hc : Covered G x.pc) (hx : x.stock i ≤ B) (hj : Plane.Parallel G i j)
    (hu : Walk (Exchange.box G i B) (up i B x).pc u p)
    (hv : Walk (Exchange.box G i B) (up i B x).pc v p) : effect u j = effect v j := by
  have he := project_walk (List.Subset.refl _) hu
  have hp := project_walk (List.Subset.refl _) hv
  have h : control B (up i B x).pc = x.pc := control_pack _ (by simpa using hx)
  rw [h] at he hp
  have eq : effect u i = effect v i := by have := height hu; have := height hv; omega
  have hz := hj _ (hc.related he hp).mem
    (by rw [Pi.sub_apply,liftRow,liftRow,projection,projection,eq,sub_self])
  rw [Pi.sub_apply,sub_eq_zero,liftRow,liftRow,projection,projection] at hz
  exact_mod_cast hz

theorem Covered.accept (hc : Covered G x.pc) (hx : x.stock i ≤ B)
    (hj : ∀ j ∈ W, Plane.Parallel G i j)
    (hu : Walk (Exchange.box G i B) (up i B x).pc u p)
    (hw : Walk (Exchange.box G i B) p w q)
    (he : ∀ s t, w = s ++ t → ∀ j ∈ W, 0 ≤ (x.stock j : ℤ) + effect u j + effect s j) :
    w ⊆ strip G x W i B := by
  intro a ha
  obtain ⟨s,t,rfl,hh,_⟩ := hw.at_source ha
  have hm := hw.subset ha
  refine mem_strip.mpr ⟨hm,?_⟩
  intro v hv j h'
  rw [hc.equal hx (hj j h') hv (hu.append (hh.append (.single hm))),effect_append,← add_assoc]
  exact he (s ++ [a]) t (by simp) j h'

theorem Covered.run (hc : Covered G x.pc) (hx : x.stock i ≤ B)
    (hj : ∀ j ∈ W, Plane.Parallel G i j)
    (hw : Run (Exchange.box G i B) (up i B x) w y) :
    Run (strip G x W i B) (up i B x) w y := by
  apply hw.restrict
  apply hc.accept hx hj (.nil _) hw.walk
  rintro s t rfl j _
  obtain ⟨z,hz,_⟩ := hw.cut
  rw [effect_nil,add_zero]
  exact (hz.effect_eq j).symm ▸ Int.natCast_nonneg (z.stock j)

end Private
end VASS.Ordinary.Raw.Terminal.Outer
