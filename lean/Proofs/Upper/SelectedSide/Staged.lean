import Statements.SelectedSide
import Proofs.Upper.ProjectedPart.Theorem
import Proofs.Upper.TimedSites.Plan

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L U B M N E X s h D S T p q : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W V F : Finset (Fin d)} {A : Chunk d} {a : Arc d} {H : Space d}
  {t us vs : List (Site d)} {Y : Site d} {cs : List (Chunk d)}
  {Z : MovementPlan d} {m n : List (MovementPlan d)} {α : Stock d}

theorem Staged.sites (ht : Staged G A M t) :
    ∀ Y ∈ t, Y.Ready M ∧ Y.graph ⊆ G ∧ Y.test = A.waiting := by
  obtain ⟨_,_,_,_,hh⟩ := ht
  exact hh.sites

theorem Staged.increase (ht : Staged G A L t) (hl : L ≤ M) : Staged G A M t := by
  obtain ⟨b,k,ps,hp,hh⟩ := ht
  exact ⟨b,k,ps,hp,hh.increase hl⟩

theorem Dated.placement (h : Dated G W L x w y t) : Placement G W W L x w y t := by
  induction h with
  | nil => exact .nil _
  | edge ha hf _ ih => exact .edge ha hf ih
  | stop hr hg hw hp hm _ ih => exact .stop hr hg hw.1 hw.2 hp hm ih

/-- A direct placement has a single portion with no releases. -/
theorem Dated.staged (h : Dated G A.waiting L A.start A.word A.finish t)
    (ha : A.Good G s T U) : Staged G A L t := by
  let P : Portion d :=
    ⟨A.start.pc,A.finish.pc,marking A.start,A.word,A.waiting,A.waiting,[]⟩
  have hp : P.Valid G U := by
    refine ⟨ha.run.walk,actual ha.run (fun _ _ => rfl),ha.below,Finset.Subset.refl _,
      ⟨A.word,(List.append_nil _).symm⟩,.nil _,?_,?_,?_⟩
    · intro u v he i _
      obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp he.symm
      change 0 ≤ (A.start.stock i : ℤ) + effect A.word i + effect [] i
      rw [← ha.run.effect_eq,effect_nil,add_zero]
      exact Int.natCast_nonneg _
    · exact fun _ _ => effect_nil _
    · intro i hi
      exact ((Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hi).1).elim
  refine ⟨U,A.waiting,[P],?_,?_⟩
  · have he := Portions.cons hp (.nil P.finish P.exit P.keep)
    rw [List.append_nil] at he
    exact he
  · simpa using (Placed.cons (P := P) rfl rfl rfl h.placement .nil)

theorem Selected.weaken (ht : Selected G W A L E t) (hv : V ⊆ W)
    (hl : L ≤ M) (he : E ≤ N) : Selected G V A M N t := by
  have hb : (E : ℝ) ≤ N := by exact_mod_cast he
  exact ⟨ht.access.increase hl,ht.count.trans hl,
    fun i hi u v e => (neg_le_neg hb).trans (ht.paid i (hv hi) u v e),
    fun i => (ht.finish i).trans hb⟩

end VASS.Ordinary.Raw.Terminal
