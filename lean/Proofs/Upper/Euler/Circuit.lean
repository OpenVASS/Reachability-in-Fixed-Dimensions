import Proofs.Upper.Euler.Balance
import Proofs.Upper.Graph.Erase

namespace VASS.Ordinary

variable {d p q r n m V : ℕ} {G P Q t u v w g : List (Arc d)} {a : Arc d}
    {S : Finset (Fin d)} {x y : Row d}

namespace Euler

theorem ends (ht : Walk G p t p) (ha : a ∈ t) : a.dst ∈ t.map Arc.src ++ [p] := by
  obtain ⟨l,r,he,_,hr⟩ := ht.at_source ha
  rw [he,List.map_append,List.map_cons,List.append_assoc]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ hr.start)

theorem stays (ht : Walk G p t p) (hg : G ⊆ t ++ u)
    (hn : ∀ a ∈ u, a.src ∉ t.map Arc.src ++ [p])
    (h : Walk G q w r) (hq : q ∈ t.map Arc.src ++ [p]) : r ∈ t.map Arc.src ++ [p] := by
  induction h with
  | nil => exact hq
  | cons ha _ ih =>
    exact ih (ends ht ((List.mem_append.mp (hg ha)).resolve_right fun e => hn _ e hq))

theorem meeting (ht : Walk G p t p) (hg : G ⊆ t ++ u)
    (hr : Rooted G p) (hs : u ⊆ G) (hu : u ≠ []) :
    ∃ a ∈ u, a.src ∈ t.map Arc.src ++ [p] := by
  by_contra! hn
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil u hu
  obtain ⟨w,hw⟩ := hr _ (hs ha)
  exact hn a ha (stays ht hg hn hw ht.start)

theorem complete (hr : Rooted G p) (t u : List (Arc d)) (ht : Walk G p t p) (hg : G ⊆ t ++ u)
    (hs : u ⊆ G) (he : Balanced u) :
    ∃ v, Walk G p v p ∧ v.Perm (t ++ u) := by
  by_cases hu : u = []
  · rw [hu,List.append_nil];exact ⟨_,ht,.refl _⟩
  obtain ⟨a,ha,hm⟩ := meeting ht hg hr hs hu
  obtain ⟨l,r,rfl,hl,hr'⟩ := ht.endpoint hm
  obtain ⟨c,b,hc,hp,hb⟩ := circuit hs he ha
  have hi : (l ++ r ++ u).Perm (l ++ (a::c) ++ r ++ b) := by
    refine ((hp.append_left (l ++ r))).trans ?_
    simp only [List.append_assoc]
    exact (List.perm_append_comm_assoc r (a::c) b).append_left l
  obtain ⟨v,hv,hw⟩ := complete hr _ b ((hl.append hc).append hr') (hg.trans hi.subset)
    (fun _ e => hs (hp.symm.subset (List.mem_append_right _ e))) hb
  exact ⟨_,hv,hw.trans hi.symm⟩
termination_by u.length
decreasing_by
  have hl := hp.length_eq
  simp only [List.length_append,List.length_cons] at hl
  omega

end Euler

theorem euler_circuit : EulerCircuit := by
  intro d G p w hr hs hg hb
  exact Euler.complete hr [] w (.nil p) hg hs hb

end VASS.Ordinary
