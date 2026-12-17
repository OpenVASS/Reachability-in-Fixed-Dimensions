import Proofs.Upper.ResidueStops.Prepare

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}

variable {I : Type} {R : I → Site d} {C : CheckList d} {H N X : ℕ} {α : Stock d}
  {Z : MovementPlan d} {cs : List (Chunk d)} {m : List (MovementPlan d)}
  {l : List (Slice d)} {P : Slice d}

namespace CheckList.Printed

theorem remaining (C : CheckList d) (ha : A.Good G s h U) :
    (C.slice A).remaining = A.after := by
  change A.waiting \ (A.waiting \ A.after) = _
  ext i
  simp only [Finset.mem_sdiff]
  exact ⟨fun ⟨hi,h⟩ => by_contra (fun hn => h ⟨hi,hn⟩),
    fun hi => ⟨ha.progress.1 hi,fun h => h.2 hi⟩⟩

theorem increase {b c : Row d} (h : ProposedRoute G J R s H S D q p W b l)
    (hy : ∀ i ∈ W, b i ≤ c i) : ProposedRoute G J R s H S D q p W c l := by
  cases h with
  | nil => exact .nil
  | cons hb he hl => exact .cons hb (fun i hi => (he i hi).trans (hy i hi)) hl

theorem cons_route (hc : C.Printed G A.start w A.finish t D S)
    (ha : A.Good G s h U) (hp : (C.slice A).Proposed G J R s H S D)
    (hl : ProposedRoute G J R s H S D A.finish.pc p A.after (marking A.finish) l) :
    ProposedRoute G J R s H S D A.start.pc p A.waiting (marking A.start) (C.slice A :: l) := by
  have he : (C.slice A).beginAt = A.start.pc := hc.start
  have hf : (C.slice A).endAt = A.finish.pc := hc.finish
  rw [← he]
  refine .cons hp (fun _ _ => le_rfl) ?_
  rw [hf,remaining C ha]
  apply increase hl
  intro i hi
  change marking A.finish i ≤ A.target i
  rw [Chunk.target,if_pos hi]
  exact le_rfl

theorem moves (hc : C.Printed G A.start w A.finish t D S) :
    (C.slice A).sumBefore (C.slice A).part.stops = billSum t := by
  rw [billSum,← hc.sites,List.map_map];rfl

theorem cons_design (hc : C.Printed G Z.part.start w Z.part.finish Z.sites D S)
    (ht : MovementPlan.Tests J N α (Z::m))
    (hl : Slice.Design J N (Z.following α) l) :
    Slice.Design J N α (C.slice Z.part :: l) := by
  refine ⟨?_,?_⟩
  · intro i hi b c he
    have hz : Z.sites = b.map C.site ++ c.map C.site := by
      rw [← hc.sites,show marks C.script = b ++ c from he,List.map_append]
    have h := ht.1 i hi _ _ hz
    rw [billSum,List.map_map] at h
    exact h
  · have he : (C.slice Z.part).next α = Z.following α := by
      funext i
      rw [Slice.next,hc.moves];rfl
    rwa [he]

end CheckList.Printed
end VASS.Ordinary.Raw.Terminal
