import Proofs.Upper.VisitSlices.Pool

/-! An interval can begin and end inside a single visit. Moves need only
be offered on the new interval, independently of the previous choice. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping

variable {d P a b c i j k T L : ℕ} {G u v w : List (Arc d)} {C : Chunk d}
  {J : Journey d} {x y : Config d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m : List (Stock d)} {W : Finset (Fin d)}

theorem PoolAt.crop (hp : PoolAt G C D) (hd : D.Valid G C)
    (ha : D.first ≤ i) (hi : i ≤ j) (hb : j ≤ D.last) (hm : OfferedList G C i j m) :
    let E : Visit d P := ⟨i,j,D.letter,m⟩
    E.Valid G C ∧ PoolAt G C E := by
  refine ⟨⟨hi,hb.trans hd.end_le,hm,?_,hp j (ha.trans hi) hb⟩,?_⟩
  · intro k h₁ h₂
    exact hd.include_moves _ (ha.trans h₁) (h₂.trans hb)
  intro k h₁ h₂
  exact hp _ (ha.trans h₁) (h₂.trans hb)

theorem PoolsAt.subset (h : PoolsAt G C cs) (hd : ds ⊆ cs) : PoolsAt G C ds :=
  fun D hm => h D (hd hm)

theorem PoolsAt.divide (h : PoolsAt G C (cs++ds)) : PoolsAt G C cs ∧ PoolsAt G C ds :=
  ⟨h.subset (List.prefix_append _ _).subset,h.subset (List.suffix_append _ _).subset⟩

theorem PoolsAt.append (h : PoolsAt G C cs) (h' : PoolsAt G C ds) : PoolsAt G C (cs++ds) := by
  intro D hd
  rcases List.mem_append.mp hd with e | e
  · exact h D e
  exact h' D e

theorem PoolsAt.drop (h : PoolsAt G C (D::cs)) : PoolsAt G C cs :=
  h.subset (fun _ hm => List.mem_cons_of_mem _ hm)

end VASS.Ordinary.Raw.Terminal.Outer
