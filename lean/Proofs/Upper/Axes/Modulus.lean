import Proofs.Upper.Axes.Direction

/-! The product of all 2d positive multipliers works simultaneously.
For d = 0 it is the empty product, namely one. -/

namespace VASS.Ordinary

variable {d : ℕ}

def axisVector (a : Fin d × Bool) : Row d :=
  fun j => if j = a.1 then oriented a.2 1 else 0

theorem axis_vector_le (a : Fin d × Bool) (j : Fin d) :
    (axisVector a j).natAbs ≤ 1 := by
  unfold axisVector
  split
  · unfold oriented
    split <;> decide
  decide

theorem synchronize {G : List (Arc d)} {p N : ℕ}
    (h : ∀ a : Fin d × Bool, ∃ w, ∃ t : ℕ, Walk G p w p ∧ w.length ≤ N ∧
      0 < t ∧ t ≤ N ∧ ∀ j, effect w j = (t : ℤ) * axisVector a j) :
    ∃ D, 0 < D ∧ D ≤ N^(d*2) ∧ Axis G p D (D*N) := by
  choose w t hw using h
  let D := ∏ a, t a
  have hp : 1 ≤ D := by
    rw [← Finset.prod_const_one (s := (Finset.univ : Finset (Fin d × Bool)))]
    exact Finset.prod_le_prod' fun a _ => (hw a).2.2.1
  have hb : D ≤ N^(d*2) := by
    have e : D ≤ ∏ _a : Fin d × Bool, N :=
      Finset.prod_le_prod' fun a _ => (hw a).2.2.2.1
    simpa [Fintype.card_prod] using e
  refine ⟨D,hp,hb,fun i neg => ?_⟩
  let a := (i,neg)
  have hd : t a ∣ D := Finset.dvd_prod_of_mem t (Finset.mem_univ a)
  refine ⟨copies (w a) (D/t a),(hw a).1.copies _,?_,fun j => ?_⟩
  · rw [copies_length]
    exact Nat.mul_le_mul (Nat.div_le_self _ _) (hw a).2.1
  · rw [effect_copies,(hw a).2.2.2.2,← mul_assoc,← Int.natCast_mul,Nat.div_mul_cancel hd]
    cases neg <;> by_cases hj : j = i <;> simp [axisVector,a,oriented,hj]

theorem Axis.mono {G : List (Arc d)} {p D M N : ℕ} (h : Axis G p D M) (e : M ≤ N) :
    Axis G p D N := by
  intro i neg
  obtain ⟨w,hw,hl,he⟩ := h i neg
  exact ⟨w,hw,hl.trans e,he⟩

theorem common_modulus : CommonModulus := by
  obtain ⟨c,hc⟩ := closed_direction
  have hs := Price.basic
  have h₁ := (hs.add (.const 1)).elementary c
  have h₂ := h₁.pow (hs.mul (.const 2))
  obtain ⟨k,hk⟩ := h₂.pair (h₂.mul h₁)
  refine ⟨k,?_⟩
  intro d A h hn p hp
  obtain ⟨D,hD,hb,ha⟩ := synchronize
    (fun a => hc A h hn p hp 1 (axisVector a) (axis_vector_le a))
  have he := hb.trans (Nat.pow_le_pow_right
    (show 0 < elementary c (A.size+1) by have := elementary_ge c (A.size+1);omega)
    (Nat.mul_le_mul_right _ A.width_le))
  exact ⟨D,hD,he.trans (hk _).1,ha.mono ((Nat.mul_le_mul_right _ he).trans (hk _).2)⟩

end VASS.Ordinary
