import Proofs.Upper.Joint.Model

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

def edge (x y : Stocking d) : Model d where
  X := Fin d ⊕ Fin d
  R := Fin d
  finX := inferInstance
  finR := inferInstance
  row i := Sum.elim (-one i) (one i)
  old := Sum.elim x y
  left := Sum.inl
  right := Sum.inr

theorem read_edge (i : Fin d) (v : Fin d ⊕ Fin d → ℕ) :
    Linear.read (Sum.elim (-one i) (one i)) v = (v (.inr i) : ℤ) - v (.inl i) := by
  rw [read_pair,read_neg,read_one,read_one,add_comm,sub_eq_add_neg];rfl

theorem edge_valid (hb : 0 < B) (hd : d ≤ B)
    (h : Admits B T (bridge x y)) :
    (edge x y).Valid (bridge x y) B T := by
  refine ⟨?_,?_,?_,?_,rfl,rfl,?_⟩
  · change Fintype.card (Fin d ⊕ Fin d) ≤ _
    rw [Fintype.card_sum,Fintype.card_fin,size,mul_one];omega
  · change Fintype.card (Fin d) + d ≤ _
    rw [Fintype.card_fin,size,mul_one];omega
  · intro i j
    change Fin d at i
    change Fin d ⊕ Fin d at j
    cases j with
    | inl j =>
      change (-(one i j)).natAbs ≤ B
      rw [Int.natAbs_neg];exact one_fits i j hb
    | inr j => exact one_fits i j hb
  · intro i
    dsimp only [edge]
    rw [read_edge]
    exact h i
  · intro v t ht hs _ _
    refine ⟨?_,fun i => ?_⟩
    · rw [size,mul_one];exact Nat.mul_pos (Nat.mul_pos hb ht) ht
    · have he := hs i
      dsimp only [edge] at he
      rw [read_edge,read_edge] at he
      exact he

end VASS.Ordinary.Raw.Chain
