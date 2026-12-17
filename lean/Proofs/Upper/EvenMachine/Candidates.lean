import Proofs.Upper.EvenMachine.Rows

namespace VASS.Ordinary.EvenMachine

variable {d m b z y t s : ℕ} {A : Instance d} {x : Config d}
    {a : Arc d} {w : Word} {p : List (Arc d)}

theorem candidates : Candidates := by
  intro d A s hA
  obtain ⟨z,hz,hx,hleft⟩ := store_input hA A.source_le leftPart
    (fun _ h => A.src_lt h) (fun a h i => by
      have := A.change_lt h i
      change (a.change i).toNat < _
      omega)
  obtain ⟨y,hy,hw,hright⟩ := store_input hA A.target_le rightPart
    (fun _ h => A.dst_lt h) (fun a h i => by
      have := A.change_lt h i
      change (-(a.change i)).toNat < _
      omega)
  refine ⟨A.width_le.trans hA,A.count_le.trans hA,z,hz,y,hy,?_⟩
  have he : (fun i : Fin A.graph.length => arcAt d (2^s) z y i.val) = A.graph.get :=
    funext fun i => arc_eq (hleft i) (hright i)
  rw [candidate,hx,hw,he,List.ofFn_get]

theorem valid_test : ValidTest := by
  intro d w
  constructor
  · rintro ⟨A,rfl⟩
    obtain ⟨_,hm,z,hz,y,hy,e⟩ := candidates d A _ (size_bounds A).1
    exact ⟨A.graph.length,Nat.lt_succ_of_le hm,z,hz,y,hy,congrArg pack e⟩
  · rintro ⟨m,_,z,_,y,_,he⟩
    exact ⟨_,he⟩

theorem valid_width (h : valid d w) : d ≤ w.length := by
  obtain ⟨A,rfl⟩ := h
  exact A.width_le.trans (size_bounds A).1

end VASS.Ordinary.EvenMachine
