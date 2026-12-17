import Proofs.Upper.Aligned.Partition

namespace VASS.Linear

variable {α : Type} {d M : ℕ} {f : α → Fin d → ℤ} {w : List α} {a : α}

theorem partition_base (h : ∀ x ∈ a::w, ∀ i, (f x i).natAbs ≤ M) :
    ∃ (v : List α) (bs : List (List α)), w.Perm (v ++ bs.flatten) ∧
      v.length ≤ chunkSize d (M+1) ∧ ∀ b ∈ bs, b.length ≤ chunkSize d (M+1) ∧
        Aligned (sumRows f (a::w)) (sumRows f b) := by
  classical
  obtain ⟨ps,hp,he⟩ := aligned_partition f (a::w) _ h
  obtain ⟨c,hc,ha⟩ := List.mem_flatten.mp (hp.subset List.mem_cons_self)
  have h₁ := (List.perm_cons_erase hc).flatten
  rw [List.flatten_cons] at h₁
  have h₂ := List.perm_cons_erase ha
  refine ⟨c.erase a,ps.erase c,?_,?_,fun b hb => he b (List.erase_subset hb)⟩
  · exact ((hp.trans h₁).trans (h₂.append_right _)).cons_inv
  · have := h₂.length_eq
    rw [List.length_cons] at this
    have := (he c hc).1
    omega

end VASS.Linear

namespace VASS.Ordinary.Raw.Plane

open Linear

variable {d : ℕ} {w a : List (Arc d)} {cs t : List (List (Arc d))}
  {bs : List (List (List (Arc d)))}

theorem effect_sums (cs : List (List (Arc d))) : sumRows effect cs = effect cs.flatten :=
  funext fun i => (effect_flatten cs i).symm

theorem regroup (h : cs.Perm (t ++ bs.flatten)) (i : Fin d) :
    effect cs.flatten i = effect t.flatten i + (bs.map fun b => effect b.flatten i).sum := by
  rw [effect_perm h.flatten,List.flatten_append,effect_append]
  congr 1
  rw [effect_flatten,List.map_flatten,List.sum_flatten,List.map_map]
  exact congrArg List.sum (List.map_congr_left fun b _ => (effect_flatten b i).symm)

end VASS.Ordinary.Raw.Plane
