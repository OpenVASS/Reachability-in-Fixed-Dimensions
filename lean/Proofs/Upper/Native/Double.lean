import Proofs.Upper.Native.Graph

namespace VASS.Ordinary.Travel

variable {d p q r B L V : ℕ} {G H w u v : List (Arc d)} {S F C U : Finset (Fin d)}
    {x y : Row d} {i j : Fin d} {a : Arc d}

def mirror (a : Arc d) : Arc (d+d) :=
  ⟨a.src,a.dst,Fin.append a.change (-a.change)⟩

def firstHalf (a : Arc (d+d)) : Arc d :=
  ⟨a.src,a.dst,fun i => a.change (Fin.castAdd d i)⟩

def twice (F : Finset (Fin d)) :=
  F.image (Fin.castAdd d) ∪ F.image (Fin.natAdd d)

theorem first_mirror (a : Arc d) : firstHalf (mirror a) = a := by
  simp [firstHalf,mirror,Fin.append_left]

theorem mirror_first {b : Arc (d+d)} (hb : b ∈ G.map mirror) : mirror (firstHalf b) = b := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
  rw [first_mirror]

theorem effect_left (w : List (Arc d)) (i : Fin d) :
    effect (w.map mirror) (Fin.castAdd d i) = effect w i := by
  induction w <;> simp [mirror,Fin.append_left, *]

theorem effect_right (w : List (Arc d)) (i : Fin d) :
    effect (w.map mirror) (Fin.natAdd d i) = -effect w i := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,effect_cons,ih,effect_cons]
    simp only [mirror,Fin.append_right,Pi.neg_apply]
    omega

theorem mirror_bound (h : BoundUpdates G V) : BoundUpdates (G.map mirror) V := by
  intro a ha i
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  cases i using Fin.addCases with
  | left j => simpa [mirror,Fin.append_left] using h b hb j
  | right j => simpa only [mirror,Fin.append_right,Pi.neg_apply,Int.natAbs_neg] using h b hb j

theorem mirror_walk (h : Walk G p w q) :
    Walk (G.map mirror) p (w.map mirror) q := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih => exact .cons (List.mem_map_of_mem he) ih

theorem first_walk {v : List (Arc (d+d))} (h : Walk (G.map mirror) p v q) :
    ∃ w, Walk G p w q ∧ w.map mirror = v := by
  have hi (b) (hb : b ∈ G.map mirror) : firstHalf b ∈ G := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    rw [first_mirror];exact ha
  refine ⟨v.map firstHalf,?_,?_⟩
  · induction h with
    | nil => exact .nil _
    | cons ha _ ih => exact .cons (hi _ ha) ih
  · rw [List.map_map]
    exact (List.map_congr_left (g := id) fun _ he => mirror_first (h.subset he)).trans
      (List.map_id _)

end VASS.Ordinary.Travel
