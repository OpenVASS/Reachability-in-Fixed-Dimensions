import Statements.DeepSplit
import Proofs.Upper.Graph.Effects

/-! Reversal negates every change and reverses the edge order. Cuts
correspond bijectively, preserving their natural stocks. -/

namespace VASS.Ordinary

variable {d : ℕ} {G u v w : List (Arc d)} {x y : Config d}

@[simp] theorem Arc.reverse_reverse (a : Arc d) : a.reverse.reverse = a := by
  simp [Arc.reverse]

@[simp] theorem back_nil : back ([] : List (Arc d)) = [] := rfl

@[simp] theorem back_append (u v : List (Arc d)) :
    back (u ++ v) = back v ++ back u := by simp [back]

@[simp] theorem back_cons (a : Arc d) (w : List (Arc d)) :
    back (a::w) = back w ++ [a.reverse] := by simp [back]

@[simp] theorem back_back (w : List (Arc d)) : back (back w) = w := by
  induction w <;> simp [*]

@[simp] theorem back_length (w : List (Arc d)) : (back w).length = w.length := by
  simp [back]

theorem back_mem {a : Arc d} (h : a ∈ G) : a.reverse ∈ back G :=
  List.mem_map.mpr ⟨a,List.mem_reverse.mpr h,rfl⟩

theorem Arc.Fires.reverse {a : Arc d} (h : a.Fires x y) : a.reverse.Fires y x := by
  refine ⟨h.2.1,h.1,fun i => ?_⟩
  rw [h.2.2]
  simp [Arc.reverse]

theorem Run.reverse (h : Run G x w y) : Run (back G) y (back w) x := by
  induction h with
  | nil => exact .nil _
  | cons ha hf _ ih =>
    rw [back_cons]
    exact ih.append (.single (back_mem ha) hf.reverse)

theorem Walk.reverse {p q : ℕ} (h : Walk G p w q) : Walk (back G) q (back w) p := by
  induction h with
  | nil => exact .nil _
  | cons ha _ ih =>
    rw [back_cons]
    exact ih.append (.single (back_mem ha))

@[simp] theorem effect_back (w : List (Arc d)) (i : Fin d) :
    effect (back w) i = -effect w i := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [back_cons,effect_append,ih,effect_cons,effect_cons,effect_nil]
    simp only [Arc.reverse]
    omega

theorem Depth.Separate.reverse {S : Finset (Fin d)} {T : ℕ}
    (he : Depth.Separate G x w S T) (h : Run G x w y) :
    Depth.Separate (back G) y (back w) S T := by
  intro i hi
  obtain ⟨u,v,z,rfl,hu,hz⟩ := he i hi
  exact ⟨_,_,z,back_append _ _,(h.cut_unique hu).reverse,hz⟩

end VASS.Ordinary
