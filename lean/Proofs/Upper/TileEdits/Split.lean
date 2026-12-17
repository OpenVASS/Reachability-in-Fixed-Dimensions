import Statements.TileEdits
import Proofs.Upper.EditSelection.Theorem

/-! Assign each single-copy operation to one occurrence. Multiset
addition keeps track of the unused occurrences across a concatenation. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}

open Multiset

variable {α β : Type} {f : α → β} {a₁ a₂ : Multiset β} {u₁ u₂ : Multiset α}

theorem distribute (h : u₁.map f ≤ a₁ + a₂) :
    ∃ l r, u₁ = l + r ∧ l.map f ≤ a₁ ∧ r.map f ≤ a₂ := by
  induction u₁ using Multiset.induction_on generalizing a₁ a₂ with
  | empty => exact ⟨0,0,by simp,by simp,by simp⟩
  | cons a s ih =>
    rw [Multiset.map_cons] at h
    have ha := mem_of_le h (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_add.mp ha with e|e
    · obtain ⟨z,rfl⟩ := exists_cons_of_mem e
      rw [Multiset.cons_add,Multiset.cons_le_cons_iff] at h
      obtain ⟨l,r,rfl,hl,hr⟩ := ih h
      exact ⟨a ::ₘ l,r,(cons_add ..).symm,by rw [Multiset.map_cons]; exact cons_le_cons _ hl,hr⟩
    · obtain ⟨z,rfl⟩ := exists_cons_of_mem e
      rw [Multiset.add_cons,Multiset.cons_le_cons_iff] at h
      obtain ⟨l,r,rfl,hl,hr⟩ := ih h
      exact ⟨l,a ::ₘ r,(add_cons ..).symm,hl,by rw [Multiset.map_cons]; exact cons_le_cons _ hr⟩

theorem bind_le (g : α → Multiset β) (h : u₁ ≤ u₂) : u₁.bind g ≤ u₂.bind g := by
  obtain ⟨z,rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [add_bind]
  exact Multiset.le_iff_exists_add.mpr ⟨_,rfl⟩

theorem repeat_bind (g : α → Multiset β) (a : α) (n : ℕ) :
    (Multiset.replicate n a).bind g = n • g a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ,cons_bind,ih,succ_nsmul,add_comm]

theorem Packed.part (hp : Packed G S p x w q s) :
    s.bind Pattern.letters ≤ (w : Multiset (Arc d)) := by
  induction hp with
  | skip => simp
  | keep => simp
  | join _ _ ih₁ ih₂ =>
    rw [add_bind,← coe_add]
    exact add_le_add ih₁ ih₂

end VASS.Ordinary.Travel.Pricing.Tiles
