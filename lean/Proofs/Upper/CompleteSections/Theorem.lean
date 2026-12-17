import Proofs.Upper.CompleteSections.Compact

namespace VASS.Linear.Greedy

variable {X I : Type} {f : X → I} {S S' : Finset I} {w u v t z : List X}
    {x y : X} {a b n k l : ℕ}

theorem Blocks.divide (h : Blocks f S (a+b) w) :
    ∃ u v, w = u++v ∧ Blocks f S a u ∧ Blocks f S b v := by
  induction a generalizing w with
  | zero =>
    rw [Nat.zero_add] at h
    exact ⟨[],w,rfl,.nil,h⟩
  | succ a ih =>
    rw [Nat.succ_add] at h
    cases h with
    | cons hf ht h =>
      obtain ⟨u,v,rfl,h₁,h₂⟩ := ih h
      exact ⟨_,v,(List.append_assoc ..).symm,.cons hf ht h₁,h₂⟩

theorem Blocks.full (h : Blocks f S (n+1) w) : Full f S w := by
  cases h with
  | cons hf =>
    intro i hi
    obtain ⟨x,hx,he⟩ := hf i hi
    exact ⟨_,List.mem_append_left _ hx,he⟩

theorem complete_sections : CompleteSections := by
  intro X I f S w n hs hu
  induction n generalizing w with
  | zero =>
    by_cases hf : Full f S w
    · obtain ⟨u,x,v,rfl,hz,ht⟩ := shortest hs hu hf
      exact .inr ⟨u,x,v,rfl,.one hz ht,.last ht⟩
    exact .inl ⟨0,le_rfl,.last (hu.smaller hf)⟩
  | succ n ih =>
    by_cases hf : Full f S w
    · obtain ⟨u,x,v,rfl,hz,ht⟩ := shortest hs hu hf
      rcases ih u (hu.subset (List.subset_append_left _ _)) with ⟨k,hk,h⟩|⟨z,y,t,rfl,hb,hr⟩
      · exact .inl ⟨_,Nat.succ_le_succ hk,h.snoc x ht⟩
      · exact .inr ⟨z,y,t++x::v,by simp,hb.append (.one hz ht),hr.snoc x ht⟩
    exact .inl ⟨0,Nat.zero_le _,.last (hu.smaller hf)⟩

end VASS.Linear.Greedy
