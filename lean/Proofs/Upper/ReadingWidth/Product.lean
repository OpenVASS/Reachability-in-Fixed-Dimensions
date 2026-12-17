import Proofs.Upper.ReadingWidth.Readings

/-! A path of zero stored displacement ending above the same control
must return to the very same product control. The assertion holds
after restriction to the word. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

theorem RigidStore.of_product (hs : K ⊆ MultiStore.graph G B (units D)) :
    RigidStore K (MultiStore.control B (units D)) D := by
  intro p q w hw hf he
  apply NoOpposite.equal_readings hs hw hf
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  rw [Ordinary.cost,Eliminate.pair_unit,he _ (Finset.mem_toList.mp hi)]

theorem rigid_chunk (hl : G.length ≤ L) (hv : BoundUpdates G M) (ha : A.Good G s b U)
    (hd : D ⊆ A.after) :
    ∃ (K : List (Arc d)) (f : ℕ → ℕ) (C : Chunk d), K.length ≤ storedSize d L s ∧
      BoundUpdates K M ∧ StoredChunk G K f D A C ∧ C.Good K s b U ∧ RigidStore K f D := by
  classical
  have hb : Travel.Below D (marking A.start) A.word s :=
    fun _ _ he _ hi => ha.remainder _ _ he _ (hd hi)
  let fs := units D
  let Q := MultiStore.graph G s fs
  let f := MultiStore.control s fs
  let x := MultiStore.lift s A.start fs
  let y := MultiStore.lift s A.finish fs
  obtain ⟨hi,w,hu,he⟩ := (MultiStore.correct G s fs A.start A.finish A.word).mp
    ⟨ha.run,boxes (fun _ _ => rfl) hb⟩
  have ht : ∀ a ∈ fs, (Linear.read a A.finish.stock).natAbs ≤ s :=
    fun a ha' => boxes (z := A.start) (fun _ _ => rfl) hb _ ha' _ [] A.finish
      (List.append_nil _).symm ha.run
  have hr : ExactRun G Q f D A.start A.finish A.word x y w :=
    ⟨⟨fun _ h => MultiStore.edge h,fun _ _ h => restores_units
      (G := G) (B := s) (List.Subset.refl Q) h⟩,hu,control_lift hi,control_lift ht,
      MultiStore.stock_lift ..,MultiStore.stock_lift ..,he⟩
  have hQ : Q.length ≤ storedSize d L s := (MultiStore.length_bound ..).trans
    (Nat.mul_le_mul hl (Nat.pow_le_pow_right (Store.positive s) (units_length _)))
  let C : Chunk d := ⟨x,y,w,A.waiting,A.after⟩
  let K := Q.filter fun a => a ∈ w
  have hs : K ⊆ Q := fun _ h => (List.mem_filter.mp h).1
  have hu : K ⊆ w := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hw : w ⊆ K := fun _ h => List.mem_filter.mpr ⟨hr.walk.subset h,decide_eq_true h⟩
  have ht : C.forget f = A := by
    unfold C Chunk.forget
    simp only [hr.first,hr.last,hr.initial,hr.final,hr.word]
  have ho : StoredChunk G K f D A C := ⟨hr.toExactMap.restrict hs,hu,ht,
    fun h _ ha => h.alphabet hs ha⟩
  exact ⟨K,f,C,(List.length_filter_le ..).trans hQ,fun a h => hv (Travel.relabel f a) (hr.edge _ (hs h)),ho,
    ho.good ha (hr.walk.restrict hw),RigidStore.of_product hs⟩

theorem WidePair.small (ha : A.Good G s h U) : ¬WidePair A s := by
  rintro ⟨p,_,i,hi,ξ,η,_,⟨u,v,he,hu⟩,hlt⟩
  have hh : η i ≤ s := ha.small _ hi u v ⟨p,η⟩ he (hu.mono ha.run.subset)
  omega

theorem WidePair.bound (ha : A.Good G s h U) (hn : ¬WidePair A B) :
    ¬WidePair A (min s B) := by
  rcases le_total s B with h|h
  · rw [min_eq_left h]
    exact WidePair.small ha
  rwa [min_eq_right h]

end VASS.Ordinary.Raw.Terminal.Outer
