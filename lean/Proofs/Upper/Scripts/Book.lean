import Statements.Scripts
import Proofs.Upper.Layers.Closed

namespace VASS.Ordinary.Travel.Layer

variable {d p q r k m n L V l z : ℕ} {G w u v : List (Arc d)}
    {a : Arc d} {c : ℕ → Check d} {x : Row d} {j : Check d}
variable {s t b : List (Event d)} {f : Check d → List (Arc d)}


@[simp] theorem marks_nil : marks ([] : List (Event d)) = [] := rfl
@[simp] theorem marks_edge (a : Arc d) (s : List (Event d)) :
    marks (.edge a::s) = marks s := rfl
@[simp] theorem marks_stop (j : Check d) (s : List (Event d)) :
    marks (.stop j::s) = j::marks s := rfl

@[simp] theorem execute_edge (f : Check d → List (Arc d)) (a : Arc d) (s : List (Event d)) :
    executeAt f (.edge a::s) = a::executeAt f s := rfl
@[simp] theorem execute_stop (f : Check d → List (Arc d)) (j : Check d) (s : List (Event d)) :
    executeAt f (.stop j::s) = f j ++ executeAt f s := rfl

@[simp] theorem bare_edge (a : Arc d) (s : List (Event d)) :
    bare (.edge a::s) = a::bare s := rfl
@[simp] theorem bare_stop (j : Check d) (s : List (Event d)) :
    bare (.stop j::s) = bare s := rfl

@[simp] theorem execute_append (f : Check d → List (Arc d)) (s t : List (Event d)) :
    executeAt f (s ++ t) = executeAt f s ++ executeAt f t := by simp [executeAt]

@[simp] theorem bare_append (s t : List (Event d)) :
    bare (s ++ t) = bare s ++ bare t := execute_append ..

@[simp] theorem marks_append (s t : List (Event d)) :
    marks (s ++ t) = marks s ++ marks t := by simp [marks]

theorem encode_append (k : ℕ) (s t : List (Event d)) :
    encode k (s ++ t) = encode k s ++ encode (k+(marks s).length) t := by
  induction s generalizing k with
  | nil => simp [encode]
  | cons e s ih =>
    cases e with
    | edge a => simp [encode,ih]
    | stop j =>
      simp only [List.cons_append,encode,marks_stop,List.length_cons,ih]
      rw [show k+1+(marks s).length = k+((marks s).length+1) by omega]

theorem booking (s : List (Event d)) :
    marks s = (List.range' 0 (marks s).length).map (checklist s) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [checklist,List.getElem?_eq_getElem hi]

theorem booked (h : Script G p s q) (hk : k ≤ m)
    (hc : marks s = (List.range' k (m-k)).map c) :
    Walk (graph G m c) (port k p) (encode k s) (port m q) := by
  induction h generalizing k with
  | nil =>
    have he := congrArg List.length hc
    simp only [marks_nil,List.length_nil,List.length_map,List.length_range'] at he
    obtain rfl : k = m := by omega
    exact .nil _
  | @edge a s q ha _ ih =>
    exact .cons (mem.mpr (Or.inl ⟨k,hk,a,ha,rfl⟩)) (ih hk hc)
  | @stop j s q _ ih =>
    have he := congrArg List.length hc
    simp only [marks_stop,List.length_cons,List.length_map,List.length_range'] at he
    have ht : k < m := by omega
    rw [marks_stop,show m-k = m-(k+1)+1 by omega,List.range',List.map_cons] at hc
    obtain ⟨rfl,hrest⟩ := List.cons.inj hc
    exact .cons (mem.mpr (Or.inr ⟨k,ht,Or.inl rfl⟩))
      (.cons (mem.mpr (Or.inr ⟨k,ht,Or.inr rfl⟩)) (ih ht hrest))

end VASS.Ordinary.Travel.Layer
