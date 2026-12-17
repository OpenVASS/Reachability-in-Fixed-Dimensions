import Statements.Rounds
import Proofs.Upper.Native.Lists

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}
variable {A D E X Y Z M k m n : ℕ} {t g b : List (Arc d)} {cs : List (List (Arc d))}


@[simp] theorem effort_nil : effort ([] : List (Arc d)) = 0 := rfl

@[simp] theorem effort_cons (a : Arc d) (w : List (Arc d)) :
    effort (a::w) = toll a + effort w := by simp [effort]

@[simp] theorem effort_append (u v : List (Arc d)) :
    effort (u ++ v) = effort u + effort v := by simp [effort]

theorem effort_perm (h : u.Perm v) : effort u = effort v := (h.map toll).sum_eq

@[simp] theorem effort_copies (w : List (Arc d)) (n : ℕ) :
    effort (copies w n) = n * effort w := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ,effort_append,ih,Nat.succ_mul,Nat.add_comm]

theorem effort_le (h : w ⊆ G) (hv : BoundUpdates G V) : effort w ≤ w.length*(1+V) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.cons_subset.mp h
    rw [effort_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (1+V)]
    exact Nat.add_le_add (Nat.add_le_add_left (Finset.sup_le fun i _ => hv _ ha i) _) (ih hw)

theorem length_effort (w : List (Arc d)) : w.length ≤ effort w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [List.length_cons,effort_cons,toll]
    omega

theorem effect_effort (w : List (Arc d)) (i : Fin d) : (effect w i).natAbs ≤ effort w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [effect_cons,effort_cons]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add
      ((Finset.le_sup (f := fun j => (a.change j).natAbs) (Finset.mem_univ i)).trans
        (Nat.le_add_left _ _)) ih)

theorem short_effort (h : ReachControl G p q) (hl : G.length ≤ L) (hv : BoundUpdates G V) :
    ∃ w, Walk G p w q ∧ effort w ≤ L*(1+V) := by
  obtain ⟨w,hw,ht⟩ := h.simple
  exact ⟨w,hw,(effort_le hw.subset hv).trans (Nat.mul_le_mul_right _ (ht.trans hl))⟩

theorem Native.updates (h : Native G L V) (hw : Walk G p w p) : BoundUpdates w V := by
  obtain ⟨H,_,_,hv,ht⟩ := h p
  obtain ⟨_,_,_,hm⟩ := ht p (.self _ _)
  obtain ⟨v,hv',_,he⟩ := hm.project w hw
  intro a ha i
  have he' : a.change ∈ changes v := he.symm ▸ List.mem_map_of_mem ha
  obtain ⟨b,hb,hb'⟩ := List.mem_map.mp he'
  rw [← hb']
  exact hv b (hv'.subset hb) i

theorem Native.effort (h : Native G L V) (hs : Supply G p C U cs) :
    Travel.effort cs.flatten ≤ cs.flatten.length*(1+V) := by
  apply effort_le (List.Subset.refl _)
  intro a ha
  obtain ⟨w,hw,ha⟩ := List.mem_flatten.mp ha
  obtain ⟨_,_,_,ht⟩ := hs.1 _ hw
  exact h.updates ht a ha

end VASS.Ordinary.Travel
