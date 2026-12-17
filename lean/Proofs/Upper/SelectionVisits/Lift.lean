import Proofs.Upper.SelectionVisits.Project

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ} {P : Portion d} {ps : List (Portion d)}

theorem store_cover (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hg : cycleSpace G ≤ H) (hf : F ⊆ W) (hw : Run G x w y)
    (hb : Travel.Below F (marking x) w B) :
    ∃ (K : List (Arc d)) (f : ℕ → ℕ) (x' y' : Config d) (u : List (Arc d)),
      K.length ≤ storedSize d L B ∧ BoundUpdates K L ∧
      rankOn (cycleSpace K) W + rankOn H F ≤ rankOn H W ∧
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
  refine ⟨K,f,_,_,u,?_,?_,storage_rank G K f H W F hg hf he' ?_,hu,he',
    control_lift hi,control_lift ht,MultiStore.stock_lift ..,he⟩
  · exact (MultiStore.length_bound ..).trans
      (Nat.mul_le_mul hl (Nat.pow_le_pow_right (Store.positive B) (units_length _)))
  · exact fun a ha => hv (Travel.relabel f a) (he' a ha)
  · exact fun _ _ h => restores_units (G := G) (B := B) (List.Subset.refl K) h

theorem store_inputs (c : ℕ) :
    ∃ b, ∀ d L s B, d ≤ L →
      let X := elementary b (L+s+B)
      let M := storedSize d L B
      d ≤ X ∧ M+1 ≤ X ∧ L ≤ X ∧ M*L ≤ X ∧ c ≤ X ∧ s ≤ X := by
  have e := elementary_start (id : ℕ → ℕ)
  have hm := Placed.storeBound e e e
  obtain ⟨b,hb⟩ := ((((hm.add (.const 1)).add e).add (hm.mul e)).add (.const c))
  refine ⟨b,?_⟩
  intro d L s B hd X M
  let Y := L+s+B
  have hy : storedSize Y Y Y + 1 + Y + storedSize Y Y Y * Y + c ≤ X := hb Y
  have hL : L ≤ Y := by unfold Y;omega
  have hM : M ≤ storedSize Y Y Y := by
    refine Nat.mul_le_mul hL ((Nat.pow_le_pow_right (Store.positive B) (hd.trans hL)).trans
      (Nat.pow_le_pow_left ?_ _))
    unfold Store.width Y
    omega
  have := Nat.mul_le_mul hM hL
  have : s ≤ Y := by unfold Y;omega
  omega

end VASS.Ordinary.Raw.Terminal
