import Proofs.Upper.StoredChunk.Alphabet
import Proofs.Upper.ExactStores.Theorem

/-! Restrict a product to edges of its designated run. This does not
alter any physical marking or cut on that run and prepares the floors
of all inactive coordinates. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}
variable {C : Chunk d} {Q : List (Arc d)}

theorem StoredChunk.good (h : StoredChunk G K f D A C) (ha : A.Good G s b U)
    (hw : Run K C.start C.word C.finish) : C.Good K s b U := by
  rw [← h.forget] at ha
  have limit {i : Fin d} {B : ℕ}
      (he : Limited G (C.forget f).start (C.forget f).word i B) :
      Limited K C.start C.word i B := by
    intro u v y e hu
    exact he (u.map (Travel.relabel f)) (v.map (Travel.relabel f)) (Placement.project f y)
      (by change C.word.map _ = _; rw [e,List.map_append]) (Placement.projectRun hu h.edge)
  refine ⟨hw,?_,ha.progress,ha.entry,fun _ hi => relabel_hit.mp (ha.hits _ hi),
    fun _ hi => limit (ha.ceiling _ hi),fun _ hi => limit (ha.small _ hi)⟩
  intro he
  exact ha.nonempty (by change C.word.map _ = [];rw [he];rfl)

theorem stored_chunk (hl : G.length ≤ L) (hv : BoundUpdates G M) (ha : A.Good G s b U)
    (hd : D ⊆ A.after) :
    ∃ (K : List (Arc d)) (f : ℕ → ℕ) (C : Chunk d), K.length ≤ storedSize d L s ∧
      BoundUpdates K M ∧ StoredChunk G K f D A C ∧ C.Good K s b U := by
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
    ho.good ha (hr.walk.restrict hw)⟩

end VASS.Ordinary.Raw.Terminal
