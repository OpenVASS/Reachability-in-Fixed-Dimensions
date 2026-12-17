import Proofs.Upper.InactiveRows.Theorem
import Proofs.Upper.Mixed.Theorem

/-! Full projected rank identifies every active row on the old kernel.
The preparation is needed only on its complement. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F I D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {i j : Fin d} {A' J Z : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

theorem ExactMap.working_eq (hs : ExactMap G K f D) (hg : cycleSpace G ≤ H)
    (hd : D ⊆ W) (ht : rankOn H W ≤ rankOn (cycleSpace K) W + rankOn H D) :
    working (cycleSpace K) W = working (silentSpace H D) W := by
  ext i
  rw [mem_working,mem_working]
  constructor
  · rintro ⟨hi,v,hv,he⟩
    exact ⟨hi,v,hs.space hg hv,he⟩
  exact fun h => ⟨h.1,hs.live hg hd h.1 h.2 ht⟩

theorem InactiveRows.inside (hi : InactiveRows G x D)
    (hr : ComponentRoute G x w y js bs) (hj : J ∈ js) (hw : Run G x w y) :
    InactiveRows J.graph J.start D ∧ ∀ j ∈ D, Floor (back J.graph) J.finish j := by
  obtain ⟨u,hu⟩ := Exchange.slot_prefix hr.itinerary hj hw (fun _ h => (hr.slots _ h).word)
  have hs := hr.slots _ hj
  have hf : InactiveRows J.graph J.start D :=
    ⟨fun j h _ _ e => (hi.floor j h).next hu _ _ (e.mono hs.sub),
      fun j h _ hv => hi.zero j h _ (cycleSpace_mono hs.sub hv)⟩
  refine ⟨hf,?_⟩
  intro j hm
  have ht := (links (x := J.start) (y := J.finish) (G := J.graph) hs.strong).2.2
  apply Exchange.reverse_floor hs.run ht (hf.floor _ hm) _ hs.strong
  intro c hc
  have he := hf.zero _ hm _ (Submodule.subset_span ⟨c,hc,rfl⟩)
  change (effect c j : ℝ) = 0 at he
  exact_mod_cast he

namespace MixedProduct

theorem live_rank (hi : BothSigns G i) : 1 ≤ rankOn (cycleSpace G) {i} := by
  obtain ⟨u,hu,he⟩ := hi.1
  apply (Outer.active_responsive _).rank _ (Finset.mem_singleton_self i)
  exact Outer.mem_active.mpr ⟨liftRow (effect u),Submodule.subset_span ⟨u,hu,rfl⟩,
    by simpa [liftRow] using he.ne'⟩

open Store Exchange

theorem exact_trim (G : List (Arc d)) (x : Config d) (i : Fin d) (B : ℕ) :
    ExactMap G (trim G x i B) (control B) {i} := by
  refine ⟨fun _ h => (edge_facts (trim_sub h)).1,?_⟩
  intro p w hw j hj
  obtain rfl := Finset.mem_singleton.mp hj
  simpa [cost] using cycle_zero trim_sub hw

theorem trim_inactive (G : List (Arc d)) (x : Config d) (i : Fin d) (B : ℕ) (W : Finset (Fin d)) :
    InactiveRows (trim G x i B) (up i B x) (W \ working (silentSpace (cycleSpace G) {i}) W) := by
  have hz : ∀ j ∈ W \ working (silentSpace (cycleSpace G) {i}) W,
      ∀ v ∈ silentSpace (cycleSpace G) {i}, v j = 0 := by
    intro j hj v hv
    obtain ⟨hW,hn⟩ := Finset.mem_sdiff.mp hj
    exact of_not_not fun h => hn (mem_working.mpr ⟨hW,v,hv,h⟩)
  refine ⟨?_,fun j h v hv => hz j h v ((exact_trim G x i B).space le_rfl hv)⟩
  intro j hj
  apply Exchange.floor
  intro v hv he
  exact hz j hj v ⟨hv,fun k hk => (Finset.mem_singleton.mp hk).symm ▸ he⟩

end MixedProduct
end VASS.Ordinary.Raw.Terminal
