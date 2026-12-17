import Proofs.Upper.Lattice.Space
import Proofs.Upper.Graph.Erase
import Proofs.Upper.Graph.Effects

/-! Differences of paths through the same visits lie in the joint
space. No assumption about enabling the common return path is needed. -/

namespace VASS.Ordinary

open Linear

variable {I : Type} {d p : ℕ} {G w : List (Arc d)} {A : Fin d → I → ℤ}

theorem inventory_space (cs : List (List (Arc d)))
    (h : ∀ c ∈ cs, InSpace A (effect c)) : InSpace A (effect cs.flatten) := by
  induction cs with
  | nil =>
    simp only [List.flatten_nil,show effect ([] : List (Arc d)) = fun _ => 0 from funext effect_nil]
    exact InSpace.zero
  | cons c cs ih =>
    rw [List.flatten_cons,show effect (c ++ cs.flatten) =
      fun j => effect c j + effect cs.flatten j from funext (effect_append _ _)]
    exact (h c List.mem_cons_self).add (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem Walk.space (h : Walk G p w p) (he : ∀ c, SimpleCycle G c → InSpace A (effect c)) :
    InSpace A (effect w) := by
  obtain ⟨cs,hc,hp⟩ := h.cycles
  rw [effect_perm hp]
  exact inventory_space cs (fun c g => he c (hc c g))

theorem parallel_difference : ParallelDifference := by
  intro d I A u v h
  induction h with
  | fixed w =>
    simp only [sub_self]
    exact InSpace.zero
  | visit he hu hv hr =>
    obtain ⟨r,hr⟩ := hr
    have ha := ((hu.append hr).space he).sub ((hv.append hr).space he)
    simpa only [effect_append,add_sub_add_right_eq_sub] using ha
  | @append u v a b _ _ i e =>
    convert i.add e using 1
    funext j
    rw [effect_append,effect_append]
    omega

end VASS.Ordinary
