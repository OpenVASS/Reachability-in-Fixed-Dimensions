import Proofs.Upper.Equations.Rows

namespace VASS.Linear.Grouping.Equations
open Minor

variable {I : Type} {d h M : ℕ} {A : I → Price d}
    {r : Fin h → I} {c : Fin h → Fin d}

variable {K : Type} [Field K]

def spanOver (K : Type) [Field K] (A : I → Price d) :=
  Submodule.span K (Set.range fun i j => (A i j : K))

def value (a : Price d) (x : Fin d → K) := ∑ k, (a k : K) * x k

theorem value_sub (a : Price d) (x y : Fin d → K) :
    value a (x-y) = value a x - value a y := by
  simp only [value,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem value_cast (a v : Price d) :
    value a (fun j => (v j : K)) = (Ordered.charge a v : K) := by
  simp only [value,Ordered.charge,Int.cast_sum,Int.cast_mul]

theorem value_place {m : ℕ} (p : Fin m → Fin d) (v : Fin m → ℤ) (x : Fin d → K) :
    value (place p v) x = ∑ k, (v k : K) * x (p k) := by
  simp only [value,place,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem vanishes (hn : (square A r c).det ≠ 0)
    (hm : ∀ m, Has A (fun _ => True) m → m ≤ h)
    {x : Fin d → K} (hx : x ∈ spanOver K A) (i : Fin d) : value (rows A r c i) x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    rw [value_cast,Ordered.charge]
    simp_rw [mul_comm (rows A r c i _),kills hn hm,Int.cast_zero]
  | zero => simp [value]
  | add x y _ _ a b =>
    simp only [value,Pi.add_apply,mul_add,Finset.sum_add_distrib] at *
    rw [a,b,zero_add]
  | smul t x _ a =>
    simp only [value,Pi.smul_apply,smul_eq_mul] at *
    simp_rw [mul_left_comm _ t,← Finset.mul_sum,a,mul_zero]

variable [CharZero K]

theorem zero_of_projection (hn : (square A r c).det ≠ 0)
    (x : Fin d → K) (hx : ∀ i, value (rows A r c i) x = 0)
    (he : ∀ k, x (c k) = 0) : x = 0 := by
  funext i
  by_cases hi : ∃ k, c k = i
  · obtain ⟨k,rfl⟩ := hi;exact he k
  have hz := hx i
  rw [rows,if_neg hi,value_place,Fin.sum_univ_succ,front_zero,cof_zero] at hz
  simp only [front_succ,he,mul_zero,Finset.sum_const_zero,add_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn)

end VASS.Linear.Grouping.Equations
