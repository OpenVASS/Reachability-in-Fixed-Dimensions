import Proofs.Upper.ProjectedStack.Inventory

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V U M p q n : ℕ} {G w u v r c t : List (Arc d)} {x y z : Config d}
  {W : Finset (Fin d)} {A : Chunk d} {a : Arc d} {cs : List (List (Arc d))}

namespace Pops

theorem atCut (h : Pops G W x M w cs r) (hw : Run G x w y) (hc : cs[n]? = some c) :
    ∃ z, Run G x (w.take (n+1)) z ∧ Return G W W (marking z) z.pc c := by
  induction h generalizing y with
  | nil => simp at hc
  | @push w cs r t b a h _ _ _ _ hb ih =>
    have hl := h.count
    obtain ⟨z,hz,hf⟩ := hw.cut
    by_cases hn : n < cs.length
    · rw [List.take_append_of_le_length (by omega : n+1 ≤ w.length)]
      exact ih hz ((List.getElem?_append_left hn).symm.trans hc)
    have hx := (List.getElem?_eq_some_iff.mp hc).choose
    rw [List.length_append,List.length_singleton] at hx
    have he : n = cs.length := by omega
    rw [List.getElem?_append_right (by omega : cs.length ≤ n),he,Nat.sub_self] at hc
    have hbc : b = c := by simpa using hc
    subst b
    rw [List.take_of_length_le (by simp;omega : (w++[a]).length ≤ n+1)]
    have hp : y.pc = a.dst := by
      cases hf with
      | cons _ hf hr => cases hr;exact hf.2.1
    have hx : marking y = marking x + effect (w++[a]) := funext fun i => hw.effect_eq i
    exact ⟨y,hw,by rw [hp,hx];exact hb⟩

theorem close (h : Pops G W x M w cs r) (hw : Run G x w y) (hv : BoundUpdates G V) :
    Closing G W x w cs M V := by
  refine ⟨⟨_,h⟩,h.count,fun _ _ => h.atCut hw,?_,?_⟩
  · intro n
    obtain ⟨t,ht⟩ := h.take n
    exact ⟨t,ht.short,ht.inventory⟩
  · intro n i
    obtain ⟨t,ht⟩ := h.take n
    have hs : t ⊆ G := by
      intro e he
      exact hw.subset (List.mem_of_mem_take (ht.inventory.mem_iff.mpr (List.mem_append_left _ he)))
    rw [effect_perm ht.inventory,effect_append,add_sub_cancel_right]
    exact (effect_bound hs i V (fun _ ha => hv _ ha i)).trans (Nat.mul_le_mul_right _ ht.short)

end Pops
end VASS.Ordinary.Raw.Terminal
