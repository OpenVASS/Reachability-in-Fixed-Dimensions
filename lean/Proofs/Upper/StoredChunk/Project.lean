import Statements.StoredChunk
import Proofs.Upper.ExactStores.Theorem

/-! Forget the finite store after selecting the peaks. Inventory
permutations and the order of the cuts are both preserved. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}
variable {C : Chunk d} {Q : List (Arc d)}

namespace StoredChunk

theorem returns (hr : Return K W W α p w) (he : ∀ a ∈ K, Travel.relabel f a ∈ G) :
    Return G W W α (f p) (w.map (Travel.relabel f)) :=
  ⟨hr.trace.map f _ he (fun _ => rfl) (fun _ => rfl),relabel_legal.mpr hr.legal,
    fun i hi => by rw [effect_relabel,hr.zero i hi]⟩

theorem offers (ho : Offers K W p α β) (he : ∀ a ∈ K, Travel.relabel f a ∈ G) :
    Offers G W (f p) α β := by
  apply Conic.mono ho
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨_,returns hw he,by rw [effect_relabel]⟩

theorem committed (ho : Committed K W D p α L β) (he : ∀ a ∈ K, Travel.relabel f a ∈ G) :
    Committed G W D (f p) α L β := by
  apply Conic.mono ho
  rintro _ ⟨w,hw,rfl,hb⟩
  have hh := relabel_block f hw
  refine ⟨_,{hh with sub := ?_},by rw [effect_relabel],?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hh.sub ha)
    exact he _ hb
  intro k
  obtain ⟨u,v,hu,hp,hv⟩ := hb k
  have h' := hp.map (Travel.relabel f)
  rw [List.map_append,copies_map] at h'
  exact ⟨_,_,returns hu he,h',(List.length_map ..).le.trans hv⟩

theorem ready (h : Y.Ready M) (f : ℕ → ℕ) : (Y.forget f).Ready M := by
  have he : ∀ a ∈ Y.graph, Travel.relabel f a ∈ Y.graph.map (Travel.relabel f) :=
    fun _ h => List.mem_map_of_mem h
  refine ⟨(List.length_map ..).le.trans h.length,?_,h.legal,?_⟩
  · intro a ha i
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact h.updates _ hb i
  rcases h.offered with ⟨hg,ho⟩ | ⟨hg,ho⟩
  · exact .inl ⟨hg,offers ho he⟩
  exact .inr ⟨hg,committed ho he⟩

theorem raised (h : Raised K W p α T w i) (he : ∀ a ∈ K, Travel.relabel f a ∈ G) :
    Raised G W (f p) α T (w.map (Travel.relabel f)) i := by
  induction h with
  | peak h => exact .peak (relabel_hit.mpr h)
  | edge _ ih =>
    rw [List.map_append]
    exact .edge ih
  | circuit hu hv hl hn _ h ih =>
    refine .circuit (hu.map f _ he (fun _ => rfl) (fun _ => rfl))
      (hv.map f _ he (fun _ => rfl) (fun _ => rfl)) ?_ ?_ ih ?_
    · rw [effect_relabel]
      exact relabel_legal.mpr hl
    · rw [effect_relabel]
      exact hn
    rw [effect_relabel,effect_relabel]
    exact h.imp_right fun h' => relabel_hit.mpr h'

theorem permitted (h : Permitted K C M T k Y) (he : ∀ a ∈ K, Travel.relabel f a ∈ G) :
    Permitted G (C.forget f) M T k (Y.forget f) := by
  obtain ⟨hr,hs,hw,⟨z,hz,hp,ho⟩,ha⟩ := h
  refine ⟨ready hr f,?_,hw,⟨Placement.project f z,?_,congrArg f hp,ho⟩,?_⟩
  · intro a h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact he _ (hs hb)
  · have h := Placement.projectRun hz he
    rw [List.map_take] at h
    exact h
  intro i hi
  have h := raised (ha i hi) he
  rw [List.map_take] at h
  exact h

theorem peaks (h : StoredChunk G K f D A C) (ht : AtPeaks K C M T a b t) :
    AtPeaks G A M T a b (t.map (Site.forget f)) := by
  rw [← h.forget]
  induction ht with
  | nil h => exact .nil h
  | cons h₁ h₂ hy _ ih => exact .cons h₁ h₂ (permitted hy h.edge) ih

end StoredChunk

@[simp] theorem Site.forget_moves (f : ℕ → ℕ) (t : List (Site d)) :
    (t.map (Site.forget f)).map Site.move = t.map Site.move := by
  rw [List.map_map]
  rfl

end VASS.Ordinary.Raw.Terminal
