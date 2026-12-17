import Proofs.Upper.Linear.Rays

/-! The size of an integral kernel element containing no small ray.
This proof keeps the common denominator explicit during elimination. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] {A : J → I → ℤ} {δ : ℕ} {x : I → ℕ}

def Contains (A : J → I → ℤ) (δ : ℕ) (x : I → ℕ) :=
  ∃ v, Kernel A v ∧ Bounded δ v ∧ (∃ i, 0 < v i) ∧ ∀ i, v i ≤ x i

theorem kernel_nat_diff {v : I → ℕ} {p q : ℕ}
    (hx : Kernel A x) (hv : Kernel A v) (h : ∀ i, q*v i ≤ p*x i) :
    Kernel A (fun i => p*x i - q*v i) := by
  intro j
  rw [read_sub _ h,read_smul,read_smul,hx j,hv j]
  simp

private theorem peel_estimate {a b t c e r g δ L : ℕ} (ha : 0 < a) (h₁ : b ≤ a*L)
    (h₂ : g ≤ δ) (h₃ : e < c) (h₄ : a*t = r + b*g) (h₅ : r ≤ (a*L)*(e*δ)) :
    t ≤ L*(c*δ) := by
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    a*t = r + b*g := h₄
    _ ≤ (a*L)*(e*δ) + (a*L)*δ := Nat.add_le_add h₅ (Nat.mul_le_mul h₁ h₂)
    _ = a*(L*((e+1)*δ)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₃))

private theorem peel (h : RayBound A δ) (hn : ¬Contains A δ x)
    (y : I → ℕ) (L : ℕ) (hL : 0 < L) (hy : Kernel A y) (hxy : ∀ i, y i ≤ L*x i) :
    Bounded (L*((support y).card*δ)) y := by
  by_cases he : ∃ i, 0 < y i
  · obtain ⟨v,hv,hs,hb,hp⟩ := h y hy he
    obtain ⟨i,hi,hr⟩ := least_ratio_nat y hp
    have hyi : 0 < y i := Nat.pos_of_ne_zero (fun e => hi.ne' (hs i e))
    have he' : y i ≤ v i*L := by
      by_contra! hh
      apply hn
      refine ⟨v,hv,hb,hp,fun j => ?_⟩
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hi hL)
      calc
        _ ≤ y i * v j := Nat.mul_le_mul_right _ hh.le
        _ ≤ v i * y j := hr j
        _ ≤ v i * (L*x j) := Nat.mul_le_mul_left _ (hxy j)
        _ = _ := (Nat.mul_assoc ..).symm
    let z := fun j => v i*y j - y i*v j
    have hz : Kernel A z := kernel_nat_diff hy hv hr
    have hd : (support z).card < (support y).card :=
      support_drop (fun j hj => by simp [z,hj]) hyi (by simp [z,Nat.mul_comm])
    have hzx : ∀ j, z j ≤ v i*L*x j := fun j =>
      (Nat.sub_le _ _).trans ((Nat.mul_le_mul_left _ (hxy j)).trans (Nat.mul_assoc ..).ge)
    have ih := peel h hn z (v i*L) (Nat.mul_pos hi hL) hz hzx
    intro j
    exact peel_estimate hi he' (hb j) hd (Nat.sub_add_cancel (hr j)).symm (ih j)
  · intro i
    rw [Nat.eq_zero_of_not_pos (fun hi => he ⟨_,hi⟩)]
    exact Nat.zero_le _
termination_by (support y).card

theorem RayBound.reduce (h : RayBound A δ) (hx : Kernel A x) :
    Bounded (Fintype.card I * δ) x ∨ Contains A δ x := by
  by_cases hn : Contains A δ x
  · exact .inr hn
  have he := peel h hn x 1 (by decide) hx (by simp)
  rw [one_mul] at he
  exact .inl (he.mono (Nat.mul_le_mul_right _ (Finset.card_le_univ _)))

end VASS.Linear
