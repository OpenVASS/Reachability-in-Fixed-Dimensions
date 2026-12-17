import Statements.CompleteSections

namespace VASS.Linear.Greedy

variable {X I : Type} {f : X → I} {S S' : Finset I} {w u v t z : List X}
    {x y : X} {a b n k l : ℕ}

theorem Uses.subset (h : Uses f S w) (hv : v ⊆ w) : Uses f S v :=
  fun x hx => h x (hv hx)

theorem Uses.smaller (h : Uses f S w) (hn : ¬ Full f S w) : Smaller f S w := by
  classical
  unfold Full at hn
  push Not at hn
  obtain ⟨i,hi,hh⟩ := hn
  exact ⟨_,Finset.erase_ssubset hi,fun x hx => Finset.mem_erase.mpr ⟨hh _ hx,h _ hx⟩⟩

theorem shortest (hs : S.Nonempty) (hw : Uses f S w) (hf : Full f S w) :
    ∃ u : List X, ∃ x v, w = u++x::v ∧ Full f S (x::v) ∧ Smaller f S v := by
  induction w with
  | nil =>
    obtain ⟨i,hi⟩ := hs
    obtain ⟨x,hx,_⟩ := hf _ hi
    contradiction
  | cons x w ih =>
    have hu := hw.subset (List.subset_cons_of_subset x (List.Subset.refl _))
    by_cases ht : Full f S w
    · obtain ⟨u,y,v,rfl,h₁,h₂⟩ := ih hu ht
      exact ⟨x::u,y,v,rfl,h₁,h₂⟩
    exact ⟨[],x,w,rfl,hf,hu.smaller ht⟩

theorem Blocks.append (h : Blocks f S n u) (g : Blocks f S k v) :
    Blocks f S (n+k) (u++v) := by
  induction h with
  | nil => simpa
  | cons hf hs _ ih =>
    rw [Nat.succ_add,List.append_assoc]
    exact .cons hf hs ih

theorem Blocks.one (hf : Full f S (x::v)) (hs : Smaller f S v) :
    Blocks f S 1 (x::v) := by
  simpa only [List.append_nil] using Blocks.cons hf hs Blocks.nil

theorem Fragments.snoc (h : Fragments f S n w) (x : X) (hs : Smaller f S v) :
    Fragments f S (n+1) (w++x::v) := by
  induction h with
  | last h => exact .cons h (.last hs)
  | cons h _ ih =>
    rw [List.append_assoc,List.cons_append]
    exact .cons h ih

theorem Blocks.fragments (h : Blocks f S n w) (hs : Smaller f S u) :
    Fragments f S n (u++w) := by
  induction h generalizing u with
  | nil => simpa using Fragments.last hs
  | cons _ ht _ ih => exact .cons hs (ih ht)

end VASS.Linear.Greedy
