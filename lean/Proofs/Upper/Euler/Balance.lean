import Statements.Inventory
import Proofs.Upper.Graph.Paths

namespace VASS.Ordinary

variable {d p q r n m V : ℕ} {G P Q t u v w g : List (Arc d)} {a : Arc d}
    {S : Finset (Fin d)} {x y : Row d}

theorem Walk.balance (h : Walk G p w q) :
    (q :: w.map Arc.src).Perm (p :: w.map Arc.dst) := by
  induction h with
  | nil => exact .refl _
  | @cons a w q _ _ ih =>
    exact (List.Perm.swap a.src q _).trans (.cons _ ih)

theorem Walk.balanced (h : Walk G p w p) : Balanced w := h.balance.cons_inv

theorem Balanced.perm (h : Balanced w) (he : w.Perm u) : Balanced u :=
  (he.symm.map _).trans (List.Perm.trans h (he.map _))

theorem Balanced.append (h : Balanced w) (g : Balanced u) : Balanced (w ++ u) := by
  rw [Balanced,List.map_append,List.map_append]
  exact List.Perm.append h g

theorem Balanced.remove (h : Balanced w) (g : Balanced (w ++ u)) : Balanced u := by
  unfold Balanced at *
  rw [List.map_append,List.map_append] at g
  rw [List.perm_iff_count] at h g ⊢
  intro p
  have he := g p
  rw [List.count_append,List.count_append,h] at he
  exact Nat.add_left_cancel he

namespace Euler

theorem take_edge (ha : a ∈ w)
    (he : (p :: w.map Arc.src).Perm (a.src :: w.map Arc.dst)) :
    (p :: (w.erase a).map Arc.src).Perm (a.dst :: (w.erase a).map Arc.dst) := by
  have hp := List.perm_cons_erase ha
  have ht := ((hp.symm.map Arc.src).cons p).trans (he.trans ((hp.map Arc.dst).cons _))
  exact ((List.Perm.swap p a.src _).trans ht).cons_inv

theorem close (p q : ℕ) (w : List (Arc d)) (hs : w ⊆ G)
    (he : (p :: w.map Arc.src).Perm (q :: w.map Arc.dst)) :
    ∃ t u, Walk G q t p ∧ w.Perm (t ++ u) ∧ Balanced u := by
  by_cases h : q = p
  · subst q;exact ⟨[],w,.nil _,.refl _,he.cons_inv⟩
  have hm := he.symm.subset List.mem_cons_self
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ((List.mem_cons.mp hm).resolve_left h)
  obtain ⟨t,u,ht,hp,hu⟩ := close p a.dst (w.erase a) ((List.erase_subset ..).trans hs)
    (take_edge ha he)
  exact ⟨a::t,u,.cons (hs ha) ht,(List.perm_cons_erase ha).trans (.cons a hp),hu⟩
termination_by w.length
decreasing_by
  have hlen := (List.perm_cons_erase ha).length_eq
  rw [List.length_cons] at hlen
  omega

theorem circuit (hs : w ⊆ G) (he : Balanced w) (ha : a ∈ w) :
    ∃ t u, Walk G a.src (a::t) a.src ∧ w.Perm (a::t ++ u) ∧ Balanced u := by
  obtain ⟨t,u,ht,hp,hu⟩ := close a.src a.dst (w.erase a) ((List.erase_subset ..).trans hs)
    (take_edge ha (.cons a.src he))
  exact ⟨_,_,.cons (hs ha) ht,(List.perm_cons_erase ha).trans (.cons a hp),hu⟩

end Euler
end VASS.Ordinary
