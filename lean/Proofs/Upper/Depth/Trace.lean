import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find

/-! Shorten a path by counting its possible *sources*. The final
vertex may lie outside the finite set, as at a first threshold hit. -/

namespace VASS

inductive Trace {X E : Type} (R : X → E → X → Prop) : X → List E → X → Prop
  | nil (x) : Trace R x [] x
  | cons {x y z a w} : R x a y → Trace R y w z → Trace R x (a::w) z

namespace Trace

variable {X E : Type} {R : X → E → X → Prop} {x y z : X} {u v w : List E}

theorem append (h : Trace R x u y) (g : Trace R y v z) : Trace R x (u ++ v) z := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

theorem cut (h : Trace R x (u ++ v) z) : ∃ y, Trace R x u y ∧ Trace R y v z := by
  induction u generalizing x with
  | nil => exact ⟨_,.nil _,h⟩
  | cons a u ih =>
    cases h with
    | cons e h =>
      obtain ⟨y,h₁,h₂⟩ := ih h
      exact ⟨y,.cons e h₁,h₂⟩

def Active (R : X → E → X → Prop) := {s : X // ∃ a t, R s a t}

theorem position (h : Trace R x w z) (i : Fin w.length) :
    ∃ s : Active R, Trace R x (w.take i) s.val ∧ Trace R s.val (w.drop i) z := by
  obtain ⟨s,hl,hr⟩ := cut (u := w.take i) (v := w.drop i)
    (show Trace R x (w.take i ++ w.drop i) z by rwa [List.take_append_drop])
  have he : ∃ a t, R s a t := by
    have hn : w.drop i ≠ [] := by
      intro e
      have hh := congrArg List.length e
      rw [List.length_drop,List.length_nil] at hh
      omega
    generalize w.drop i.val = l at hn hr
    cases hr with
    | nil => contradiction
    | cons g _ => exact ⟨_,_,g⟩
  exact ⟨⟨s,he⟩,hl,hr⟩

theorem trim {K : Type} [Fintype K] (h : Trace R x w z)
    (key : Active R → K) (hi : Function.Injective key) :
    ∃ u, Trace R x u z ∧ u.length ≤ Fintype.card K := by
  classical
  have ex : ∃ n, ∃ u, Trace R x u z ∧ u.length = n := ⟨w.length,w,h,rfl⟩
  obtain ⟨u,hu,e⟩ := Nat.find_spec ex
  choose s hl hr using hu.position
  have hd (i j : Fin u.length) (he : s i = s j) : j.val ≤ i.val := by
    have h₁ := hl i
    rw [he] at h₁
    have hm := Nat.find_min' ex ⟨_,h₁.append (hr j),rfl⟩
    rw [List.length_append,List.length_take,List.length_drop] at hm
    omega
  have hs : Function.Injective s :=
    fun i j he => Fin.ext (le_antisymm (hd j i he.symm) (hd i j he))
  exact ⟨u,hu,by simpa using Fintype.card_le_of_injective (key ∘ s) (hi.comp hs)⟩

end Trace
end VASS
