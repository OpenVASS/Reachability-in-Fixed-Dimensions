import Statements.SelectAxis
import Proofs.Upper.LineChart.Theorem

namespace VASS.Ordinary.Raw

open Linear.Ordered
variable {d L M N B D E R F T : ℕ} {J : Journey d}
    {G w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {A : Axis d} {C : Chart d} {a b s t : ℤ}

theorem Unfunded.motion (h : Unfunded J F i)
    (hw : Run J.graph J.start J.word J.finish) :
    F*(effect J.word i).natAbs < distance J := by
  apply lt_of_le_of_lt _ h.2
  apply Nat.mul_le_mul_left
  have := hw.effect_eq i
  omega

theorem max_motion (hw : Run J.graph J.start J.word J.finish) (i : Fin d) :
    ∃ k, (effect J.word k).natAbs = distance J := by
  obtain ⟨k,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i,Finset.mem_univ i⟩
    (fun l => ((J.finish.stock l : ℤ)-J.start.stock l).natAbs)
  refine ⟨k,?_⟩
  unfold distance
  rw [he,hw.effect_eq,add_comm,add_sub_cancel_right]

theorem Axis.no_support (g : ¬A.Support G π i j)
    (hw : SimpleCycle G w) :
    (A.scale : ℤ) * effect w j = A.stride j * effect w i + A.fee j * cost π.row w := by
  have he : A.part π i (effect w) j = 0 := of_not_not fun hh => g ⟨_,hw,hh⟩
  unfold Axis.part at he
  unfold cost
  omega

theorem Chart.Valid.vanish (h : C.Valid G π i k B)
    (hA : A.Valid G π i D) (hk : A.Support G π i k)
    (hj : ¬A.Support G π i j) : C.direction j = 0 := by
  obtain ⟨c,hc,hc'⟩ := hk
  have he : A.part π i (effect c) j = 0 := of_not_not fun hh => hj ⟨_,hc,hh⟩
  obtain ⟨hm,hf,hi⟩ := hA.along (effect c) (Submodule.subset_span ⟨c,hc,rfl⟩)
  have hz := h.equation _ hm j
  rw [hi,hf,he,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_right hc'

namespace Selection

theorem scale {x y r : ℕ} (hm : 4*M < F) (hd : 0 < D)
    (hr : 0 < r) (hf : F*r ≤ D) (hx : F*x ≤ D) (hy : F*y ≤ D) :
    M*(1+x+y+r) < D := by
  have h : F ≤ D := (Nat.le_mul_of_pos_right _ hr).trans hf
  have he : F*(1+x+y+r) ≤ 4*D := by
    rw [mul_add,mul_add,mul_add,mul_one]
    omega
  suffices he' : F*(M*(1+x+y+r)) < F*D from Nat.lt_of_mul_lt_mul_left he'
  calc
    F*(M*(1+x+y+r)) = M*(F*(1+x+y+r)) := by ring
    _ ≤ M*(4*D) := Nat.mul_le_mul_left _ he
    _ = 4*M*D := by ring
    _ < F*D := Nat.mul_lt_mul_of_pos_right hm hd

end Selection
end VASS.Ordinary.Raw
