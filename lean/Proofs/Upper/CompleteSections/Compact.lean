import Proofs.Upper.CompleteSections.Suffix

namespace VASS.Linear.Greedy

variable {X I : Type} {f : X → I} {S S' : Finset I} {w u v t z : List X}
    {x y : X} {a b n k l : ℕ}

theorem Full.compact (h : Full f S w) :
    ∃ v, List.Sublist v w ∧ Uses f S v ∧ Full f S v ∧ (v.map f).Nodup ∧ v.length = S.card := by
  classical
  induction w generalizing S with
  | nil =>
    have he : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨x,hx,_⟩ := h i hi
      contradiction
    subst S
    exact ⟨[],.refl _,by simp [Uses],h,by simp,by simp⟩
  | cons x w ih =>
    have ht : Full f (S.erase (f x)) w := by
      intro i hi
      obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
      obtain ⟨y,hy,rfl⟩ := h _ hi
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (hne rfl).elim
      exact ⟨_,hy,rfl⟩
    by_cases hx : f x ∈ S
    · obtain ⟨v,hv,hu,hf,hn,hl⟩ := ih ht
      refine ⟨x::v,hv.cons₂ _,?_,?_,?_,by rw [List.length_cons,hl,Finset.card_erase_add_one hx]⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact hx
        exact (Finset.mem_erase.mp (hu y hy)).2
      · intro i hi
        by_cases he : i = f x
        · exact ⟨_,List.mem_cons_self,he.symm⟩
        obtain ⟨y,hy,rfl⟩ := hf _ (Finset.mem_erase.mpr ⟨he,hi⟩)
        exact ⟨_,List.mem_cons_of_mem _ hy,rfl⟩
      · rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,hn⟩
        intro he
        obtain ⟨y,hy,he⟩ := List.mem_map.mp he
        exact (Finset.mem_erase.mp (hu y hy)).1 he
    rw [Finset.erase_eq_of_notMem hx] at ht
    obtain ⟨v,hv,hs⟩ := ih ht
    exact ⟨v,hv.cons x,hs⟩

theorem compact_sections : CompactSections := by
  intro X I f S w n h
  induction h with
  | nil => exact ⟨[],rfl,.refl _,by simp⟩
  | cons hf _ _ ih =>
    obtain ⟨v,hv,_,h₁,h₂,h₃⟩ := hf.compact
    obtain ⟨ws,hl,hs,hw⟩ := ih
    refine ⟨v::ws,by simp [hl],hv.append hs,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨h₁,h₂,h₃⟩
    exact hw _ ht

end VASS.Linear.Greedy
