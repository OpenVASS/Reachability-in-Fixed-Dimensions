import Statements.ExactStores
import Proofs.Upper.LocalPrivate.Theorem

/-! Map each product to its parent. Stored kernels and the old physical
stocks are preserved under composition, even after graph restriction. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {M' L' T : ℕ} {Q : List (Arc d)} {E : Finset (Fin d)}
    {x' y' x'' y'' : Config d} {g : ℕ → ℕ} {i : Fin d}

theorem ExactMap.restrict (h : ExactMap G K f D) (hs : Q ⊆ K) :
    ExactMap G Q f D :=
  ⟨fun _ e => h.edge _ (hs e),fun _ _ hw => h.restore _ _ (hw.mono hs)⟩

theorem ExactMap.comp (h : ExactMap G K f D) (h' : ExactMap K Q g E) :
    ExactMap G Q (f ∘ g) (D ∪ E) := by
  refine ⟨fun a ha => h.edge _ (h'.edge _ ha),?_⟩
  intro p w hw i hi
  rcases Finset.mem_union.mp hi with hi | hi
  · have hu := h.restore _ _ (hw.map g _ h'.edge (fun _ => rfl) (fun _ => rfl)) i hi
    rwa [effect_relabel] at hu
  exact h'.restore _ _ hw i hi

theorem ExactMap.space (h : ExactMap G K f D) (hg : cycleSpace G ≤ H) :
    cycleSpace K ≤ silentSpace H D := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,⟨⟨p,hp⟩,_⟩,rfl⟩
  have hc := closed_space (hp.map f _ h.edge (fun _ => rfl) (fun _ => rfl))
  rw [effect_relabel] at hc
  exact ⟨hg hc,fun i hi => by simp [liftRow,h.restore p w hp i hi]⟩

theorem ExactMap.rank (h : ExactMap G K f D) (hg : cycleSpace G ≤ H) (hd : D ⊆ W) :
    rankOn (cycleSpace K) W + rankOn H D ≤ rankOn H W :=
  storage_rank G K f H W D hg hd h.edge h.restore

theorem ExactRun.comp (h : ExactRun G K f D x y w x' y' u)
    (h' : ExactRun K Q g E x' y' u x'' y'' v) :
    ExactRun G Q (f ∘ g) (D ∪ E) x y w x'' y'' v := by
  refine ⟨h.toExactMap.comp h'.toExactMap,h'.walk,?_,?_,h'.initial.trans h.initial,
    h'.final.trans h.final,?_⟩
  · rw [Function.comp_apply,h'.first,h.first]
  · rw [Function.comp_apply,h'.last,h.last]
  rw [← h.word,← h'.word,List.map_map]
  rfl

theorem exact_run (hl : G.length ≤ L) (hv : BoundUpdates G M)
    (hw : Run G x w y) (hb : Travel.Below D (marking x) w B) :
    ∃ (K : List (Arc d)) (f : ℕ → ℕ) (x' y' : Config d) (u : List (Arc d)),
      K.length ≤ storedSize d L B ∧ BoundUpdates K M ∧ ExactRun G K f D x y w x' y' u := by
  let fs := units D
  let K := MultiStore.graph G B fs
  let f := MultiStore.control B fs
  obtain ⟨hi,u,hu,he⟩ := (MultiStore.correct G B fs x y w).mp
    ⟨hw,boxes (fun _ _ => rfl) hb⟩
  have he' : ∀ a ∈ K, Travel.relabel f a ∈ G := fun _ ha => MultiStore.edge ha
  have ht : ∀ a ∈ fs, (Linear.read a y.stock).natAbs ≤ B :=
    fun a ha => boxes (z := x) (fun _ _ => rfl) hb _ ha w [] y (List.append_nil _).symm hw
  refine ⟨K,f,_,_,u,?_,?_,⟨⟨he',?_⟩,hu,control_lift hi,control_lift ht,MultiStore.stock_lift ..,
    MultiStore.stock_lift ..,he⟩⟩
  · exact (MultiStore.length_bound ..).trans
      (Nat.mul_le_mul hl (Nat.pow_le_pow_right (Store.positive B) (units_length _)))
  · exact fun a ha => hv (Travel.relabel f a) (he' a ha)
  · exact fun _ _ h => restores_units (G := G) (B := B) (List.Subset.refl K) h

end VASS.Ordinary.Raw.Terminal
