import Proofs.Upper.VisitWord.Route

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

variable {C D' : Visit d L} {cs ds us vs : List (Visit d L)}
    {js : List (Journey d)} {bs : List (Arc d)}

theorem OfferedList.append (h : OfferedList G A a b m₀) (h' : OfferedList G A c n m₁)
    (hc : b ≤ c) : OfferedList G A a n (m₀++m₁) := by
  have hn : c ≤ n := by cases h' with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  induction h with
  | nil h => exact h'.sub (h.trans hc) le_rfl
  | cons h h₂ hv _ ih => exact .cons h (h₂.trans (hc.trans hn)) hv (ih hc)

theorem Visit.Valid.admits (h : C.Valid G A) : C.letter.admits C.moves.sum :=
  h.source.aggregate.trans fun _ ⟨_,hl,hr,ho⟩ => h.include_moves _ hl hr _ ho

namespace Visits

theorem le (h : Visits G A a b cs) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons hc _ ih => exact hc.order.trans (Nat.le_of_lt ih)

theorem mem (h : Visits G A a b cs) (hc : C ∈ cs) :
    a ≤ C.first ∧ C.last < b ∧ C.Valid G A := by
  induction h with
  | nil => contradiction
  | cons hv ht ih =>
    rcases List.mem_cons.mp hc with rfl|hc
    · exact ⟨le_rfl,ht.le,hv⟩
    obtain ⟨h₁,h₂,h₃⟩ := ih hc
    exact ⟨hv.order.trans (Nat.le_of_lt h₁),h₂,h₃⟩

theorem divide (h : Visits G A a b (cs++ds)) :
    ∃ c, Visits G A a c cs ∧ Visits G A c b ds := by
  induction cs generalizing a with
  | nil => exact ⟨_,.nil _,h⟩
  | cons C cs ih =>
    cases h with
    | cons hc ht =>
      obtain ⟨c,h₁,h₂⟩ := ih ht
      exact ⟨c,.cons hc h₁,h₂⟩

theorem append (h : Visits G A a b cs) (h' : Visits G A b c ds) :
    Visits G A a c (cs++ds) := by
  induction h with
  | nil => exact h'
  | cons hc _ ih => exact .cons hc (ih h')

theorem source (h : Visits G A a b cs) (ha : a < b) :
    OfferedList G A a (b-1) (cs.flatMap Visit.moves) := by
  induction h with
  | nil => omega
  | @cons C b cs hc ht ih =>
    rw [List.flatMap_cons]
    have h' := ht.le
    rcases h'.eq_or_lt with e|hl
    · cases cs with
      | nil =>
        rw [List.flatMap_nil,List.append_nil,← e,Nat.add_sub_cancel]
        exact hc.source
      | cons D ds =>
        have he := ht.mem (C := D) List.mem_cons_self
        have hh := he.1.trans he.2.2.order
        have := he.2.1
        omega
    exact hc.source.append (ih hl) (Nat.le_succ _)

theorem coarsens (h : Visits G A a b cs) :
    Coarsens (cs.flatMap Visit.moves) (cs.map fun C => C.moves.sum) ∧
    List.Forall₂ (fun C v => C.letter.admits v) cs (cs.map fun C => C.moves.sum) := by
  induction h with
  | nil => exact ⟨.nil,.nil⟩
  | cons hc _ ih => exact ⟨.cons ih.1,.cons hc.admits ih.2⟩

end Visits
end VASS.Ordinary.Raw.Terminal
