import Statements.LocalProjection
import Proofs.Upper.SelectionVisits.Lift
import Proofs.Upper.Components.Prefix

/-! A component of the product projects into one component of its parent.
Extra copies do not debit the rank of a different component. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}

namespace LocalProjection

theorem inside_map (he : ∀ a ∈ K, Travel.relabel f a ∈ G) (i : ℕ) :
    ∀ a ∈ Slot.inside K i, Travel.relabel f a ∈ Slot.inside G (f i) := by
  have reach {p q} (h : ReachControl K p q) : ReachControl G (f p) (f q) := by
    obtain ⟨w,hw⟩ := h
    exact ⟨_,hw.map f _ he (fun _ => rfl) (fun _ => rfl)⟩
  have same {p q} (h : SameComponent K p q) : SameComponent G (f p) (f q) :=
    ⟨reach h.1,reach h.2⟩
  intro a ha
  obtain ⟨ha,hs,ht⟩ := Slot.inside_mem.mp ha
  exact Slot.inside_mem.mpr ⟨he _ ha,same hs,same ht⟩

theorem stored (hr : LocalProjection G W F r) (hf : F ⊆ W)
    (he : ∀ a ∈ K, Travel.relabel f a ∈ G)
    (hz : ∀ p w, Walk K p w p → Restores F w) (i : ℕ) :
    rankOn (cycleSpace (Slot.inside K i)) W ≤ r := by
  let Z := Slot.atPoint G ⟨f i,0⟩
  have hp := hr Z (Slot.atPoint_slot ..)
  have hsub : Slot.inside K i ⊆ K := fun _ h => (Slot.inside_mem.mp h).1
  have h₀ := storage_rank Z.graph (Slot.inside K i) f (cycleSpace Z.graph) W F le_rfl hf
    (inside_map he i) (fun a w h => hz _ _ (h.mono hsub))
  exact Nat.le_of_add_le_add_right (h₀.trans hp)

theorem lift (hr : LocalProjection G W F r) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hf : F ⊆ W) (hw : Run G x w y) (hb : Travel.Below F (marking x) w B) :
    ∃ (K : List (Arc d)) (f : ℕ → ℕ) (x' y' : Config d) (u : List (Arc d)),
      K.length ≤ storedSize d L B ∧ BoundUpdates K L ∧
      (∀ i, rankOn (cycleSpace (Slot.inside K i)) W ≤ r) ∧
      Run K x' u y' ∧ (∀ a ∈ K, Travel.relabel f a ∈ G) ∧
      f x'.pc = x.pc ∧ f y'.pc = y.pc ∧ x'.stock = x.stock ∧ u.map (Travel.relabel f) = w := by
  let fs := units F
  let K := MultiStore.graph G B fs
  let f := MultiStore.control B fs
  obtain ⟨hi,u,hu,he⟩ := (MultiStore.correct G B fs x y w).mp
    ⟨hw,boxes (fun _ _ => rfl) hb⟩
  have he' : ∀ a ∈ K, Travel.relabel f a ∈ G := fun _ ha => MultiStore.edge ha
  have ht : ∀ a ∈ fs, (Linear.read a y.stock).natAbs ≤ B :=
    fun a ha => boxes (z := x) (fun _ _ => rfl) hb _ ha w [] y (List.append_nil _).symm hw
  refine ⟨K,f,_,_,u,?_,?_,hr.stored hf he' ?_,hu,he',
    control_lift hi,control_lift ht,MultiStore.stock_lift ..,he⟩
  · exact (MultiStore.length_bound ..).trans
      (Nat.mul_le_mul hl (Nat.pow_le_pow_right (Store.positive B) (units_length _)))
  · exact fun a ha => hv (Travel.relabel f a) (he' a ha)
  · exact fun _ _ h => restores_units (G := G) (B := B) (List.Subset.refl K) h

end LocalProjection
end VASS.Ordinary.Raw.Terminal
