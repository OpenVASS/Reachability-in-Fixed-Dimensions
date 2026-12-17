import Proofs.Upper.Chain.Balance

/-! At a cut, a bounded decrease of stock can be charged to the
provisional margin. On all inactive rows the two stocks agree. -/

namespace VASS.Ordinary.Central

variable {d : ℕ} {I : Type} {C : I → List (Arc d)} {S : Finset I} {n m : I → ℕ}
    {G v : List (Arc d)} {x z z' : Config d} {K E : ℕ}

structure Update (C : I → List (Arc d)) (n m : I → ℕ) (K E : ℕ) : Prop where
  count : ∀ i, m i ≤ n i + K
  loss : ∀ j S, displacement C n S j ≤ displacement C m S j + (E : ℤ)

theorem inactive.zero {j : Fin d} (h : inactive C j) :
    displacement C m S j = 0 := by unfold inactive at h;simp [displacement,h]

theorem unchanged (h : Balance x C n S v z) (g : Balance x C m S v z')
    {j : Fin d} (hi : inactive C j) : z'.stock j = z.stock j := by
  have he := h j
  have hf := g j
  rw [hi.zero] at he hf
  omega

theorem floor_shift (h : Balance x C n S v z) (g : Balance x C m S v z')
    (hp : z'.pc = z.pc) {j : Fin d} (hi : inactive C j) (hf : Floor G z j) :
    Floor G z' j := by
  intro q w hw
  rw [unchanged h g hi]
  rw [hp] at hw
  exact hf _ _ hw

namespace Update

theorem stored (hu : Update C n m K E) (h : Balance x C n S v z) (g : Balance x C m S v z')
    {j : Fin d} {L : ℕ} (he : E+L ≤ z.stock j) : L ≤ z'.stock j := by
  have := h j
  have := g j
  have := hu.loss j S
  omega

theorem marking (hu : Update C n m K E) (h : Balance x C n S v z)
    (he : ∀ j, inactive C j ∨ E ≤ z.stock j) :
    ∃ y, y.pc = z.pc ∧ Balance x C m S v y := by
  let a j := (x.stock j : ℤ) + effect v j + displacement C m S j
  have hp (j) : 0 ≤ a j := by
    unfold a
    have e := h j
    rcases he j with hi | hi
    · rw [hi.zero] at e ⊢
      omega
    · have := hu.loss j S
      omega
  exact ⟨⟨z.pc,fun j => (a j).toNat⟩,rfl,fun j => Int.toNat_of_nonneg (hp j)⟩

theorem cost (hu : Update C n m K E) (S : Finset I) :
    edges C m S ≤ edges C (fun i => n i + K) S :=
  Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hu.count i)

theorem reserve (hu : Update C n m K E) (S : Finset I) (V p : ℕ) (T W : List (Arc d)) :
    Rounding.reserve V p T W (fun i : S => C i.val) (fun i => m i.val) ≤
    need V p K T W C n S := by
  unfold need Rounding.reserve
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  apply Nat.div_le_div_right
  rw [total_eq]
  have he := total_eq (U := S) (C := C) (m := fun i => n i + K)
  exact (hu.cost S).trans he.ge

end Update
end VASS.Ordinary.Central
