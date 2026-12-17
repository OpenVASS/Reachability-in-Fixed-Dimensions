import Proofs.Upper.Linear.Sample
import Mathlib.Data.Fintype.Pi

/-! Pigeonhole on equation readings. The denominator is one more
than the number of possible signatures. The final sample is strictly
below one, so every oversized coordinate is split into two positive parts. -/

namespace VASS.Linear

private def slot {b : ℕ} (v : ℤ) (hv : v.natAbs ≤ b) : Fin (2*b+1) :=
  ⟨(v+b).toNat,by omega⟩

private theorem slot_eq {b : ℕ} {v w : ℤ} {h : v.natAbs ≤ b} {g : w.natAbs ≤ b}
    (e : slot v h = slot w g) : v = w := by
  have := congrArg Fin.val e
  unfold slot at this
  dsimp only at this
  omega

theorem collide {n : ℕ} {Y : Type} [Fintype Y] (f : Fin n → Y)
    (h : Fintype.card Y < n) : ∃ i j, i.val < j.val ∧ f i = f j := by
  by_contra! he
  have hinj : Function.Injective f := by
    intro i j hij
    have h₁ := he i j
    have h₂ := he j i
    by_cases h : i.val < j.val
    · exact False.elim (h₁ h hij)
    by_cases g : j.val < i.val
    · exact False.elim (h₂ g hij.symm)
    exact Fin.ext (by omega)
  have := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin] at this
  omega

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {M : ℕ} {x : I → ℕ}

theorem split_large (h : Fits M A) (hx : SmallReadings M A x) :
    ∃ u v : I → ℕ, (∀ i, x i = u i + v i) ∧ Kernel A u ∧
      (∀ j, read (A j) v = read (A j) x) ∧
      ∀ i, box (Fintype.card I) (Fintype.card J) M < x i → 0 < u i ∧ 0 < v i := by
  classical
  let b := (Fintype.card I + 1)*M
  let n := box (Fintype.card I) (Fintype.card J) M + 1
  let p := sample x n
  let sig : Fin n → J → Fin (2*b+1) := fun k j =>
    slot (read (A j) (p k.val)) (sample_bound x (h j) (hx j) k.isLt)
  obtain ⟨k,l,hkl,e⟩ := collide sig (by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.lt_succ_self _)
  let u := fun i => p l i - p k i
  let v := fun i => x i - u i
  have hu : ∀ i, u i ≤ x i := fun i =>
    (Nat.sub_le _ _).trans (sample_le x l.isLt i)
  have he : Kernel A u := by
    intro j
    have e₁ : read (A j) (p k) = read (A j) (p l) := slot_eq (congrFun e j)
    exact (read_sub _ (sample_mono x n hkl.le)).trans (sub_eq_zero.mpr e₁.symm)
  refine ⟨u,v,fun i => (Nat.add_sub_of_le (hu i)).symm,he,?_,?_⟩
  · intro j
    exact (read_sub _ hu).trans (by rw [he j,sub_zero])
  · intro i hi
    have h₁ := sample_strict x (by omega : 0 < n) hkl (show n ≤ x i from hi)
    have h₂ := sample_lt x l.isLt (show 0 < x i by omega)
    change 0 < sample x n l i - sample x n k i ∧
      0 < x i - (sample x n l i - sample x n k i)
    omega

end VASS.Linear
