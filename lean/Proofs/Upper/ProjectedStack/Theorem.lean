import Proofs.Upper.ProjectedStack.Lift

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V U M p q n : ℕ} {G w u v r c t : List (Arc d)} {x y z : Config d}
  {W : Finset (Fin d)} {A : Chunk d} {a : Arc d} {cs : List (List (Arc d))}

theorem projected_stack : ProjectedStack := by
  intro d G W x y w L V U hw hl hv hu
  have hbox : ∀ f ∈ units W, Store.InBox G f U x w := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    intro u v z he hr
    rw [Eliminate.read_unit,Int.natAbs_natCast]
    exact hu i (Finset.mem_toList.mp hi) u v z he hr
  obtain ⟨h₀,t,ht,he⟩ := (MultiStore.correct G U (units W) x y w).mp ⟨hw,hbox⟩
  let P := MultiStore.graph G U (units W)
  have hm : P.length ≤ storedSize d L U :=
    (MultiStore.length_bound _ _ _).trans
      (Nat.mul_le_mul hl (Nat.pow_le_pow_right (Store.positive U) (units_length W)))
  obtain ⟨cs,r,hp,_⟩ := Pops.make hm
    (fun _ _ h => restores_units (List.Subset.refl P) h) ht.walk
    (actual ht (fun _ _ => rfl))
  have hd := hp.down
  dsimp only at hd
  have hx : MultiStore.forget U (units W) (MultiStore.lift U x (units W)) = x := by
    rw [MultiStore.forget,control_lift h₀,MultiStore.stock_lift]
  rw [hx,he] at hd
  exact ⟨_,hd.close hw hv⟩

end VASS.Ordinary.Raw.Terminal
