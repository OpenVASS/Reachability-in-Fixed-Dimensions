import Proofs.Upper.Graph.Paths

/-! Simple path plus a multiset of simple cycles. This decomposition
is about control walks. It asserts no executability of an arbitrary
permutation of the edges. -/

namespace VASS.Ordinary

variable {d : ℕ} {G w : List (Arc d)} {p q : ℕ}

theorem Walk.start (h : Walk G p w q) : p ∈ w.map Arc.src ++ [q] := by
  cases h <;> simp

theorem clamp_length {α : Type} {u v : List α} (h : u.Nodup) (e : u ⊆ v) :
    u.length ≤ v.length := by
  classical
  rw [← List.toFinset_card_of_nodup h]
  exact (Finset.card_le_card (show u.toFinset ⊆ v.toFinset from fun _ hu =>
    List.mem_toFinset.mpr (e (List.mem_toFinset.mp hu)))).trans (List.toFinset_card_le v)

theorem Walk.length_le (h : Walk G p w q) (e : (w.map Arc.src).Nodup) :
    w.length ≤ G.length := by
  have g := clamp_length e (List.map_subset Arc.src h.subset)
  simpa using g

theorem SimpleCycle.length_le (h : SimpleCycle G w) : w.length ≤ G.length := by
  obtain ⟨⟨_,e⟩,_,g⟩ := h
  exact e.length_le g

theorem cycle_erasure : CycleErasure := by
  intro d G w p q h
  induction h with
  | nil p => exact ⟨[],[],.nil _,by simp,by simp,.refl _⟩
  | @cons a w q ha _ ih =>
    obtain ⟨r,cs,hr,hs,hc,hp⟩ := ih
    by_cases e : a.src ∈ r.map Arc.src ++ [q]
    · obtain ⟨u,v,rfl,hu,hv⟩ := hr.endpoint e
      rw [List.map_append,List.append_assoc,List.nodup_append] at hs
      have he : a.src ∉ u.map Arc.src := fun h =>
        hs.2.2 a.src h a.src hv.start rfl
      have hcy : SimpleCycle G (a::u) :=
        ⟨⟨_,.cons ha hu⟩,List.cons_ne_nil _ _,List.nodup_cons.mpr ⟨he,hs.1⟩⟩
      refine ⟨v,(a::u)::cs,hv,hs.2.1,?_,?_⟩
      · intro c h
        rcases List.mem_cons.mp h with rfl|h
        · exact hcy
        · exact hc _ h
      · apply (hp.cons a).trans
        have hh : ((a::u) ++ v).Perm (v ++ (a::u)) := List.perm_append_comm
        simpa only [List.flatten_cons,List.append_assoc,List.cons_append] using
          (hh.append (List.Perm.refl cs.flatten))
    · exact ⟨a::r,cs,.cons ha hr,List.nodup_cons.mpr ⟨e,hs⟩,hc,hp.cons a⟩

theorem Walk.cycles (h : Walk G p w p) :
    ∃ cs : List (List (Arc d)), (∀ c ∈ cs, SimpleCycle G c) ∧ w.Perm cs.flatten := by
  obtain ⟨r,cs,hr,hs,hc,hp⟩ := cycle_erasure G w p p h
  cases r with
  | nil => exact ⟨cs,hc,hp⟩
  | cons a r =>
    have he := (Walk.cons_iff.mp hr).1
    have hs' := (List.nodup_cons.mp hs).1
    exact False.elim (hs' (List.mem_append_right _
      (List.mem_singleton.mpr he.symm)))

end VASS.Ordinary
