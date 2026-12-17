import Proofs.Upper.Farkas.Alternative

/-! Bounded exact representations and separating prices.
Use the small-ray theorem once on each homogeneous system, with
the multiplier or the separating margin as the distinguished hit. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J] {M : ℕ} {A : J → I → ℤ} {b : I → ℤ}

theorem Represents.small {x : J → ℕ} {m : ℕ} (h : Represents A b x m) (ha : Fits M A)
    (hb : ∀ i, (b i).natAbs ≤ M) :
    let B := box (Fintype.card J + 1) (Fintype.card I) M
    ∃ u t, Represents A b u t ∧ Bounded B u ∧ t ≤ B := by
  let R : I → J ⊕ Unit → ℤ := fun i => Sum.elim (fun j => A j i) (fun _ => -b i)
  have hs : Fits M R := by
    rintro i (j|j)
    · exact ha j i
    simpa [R] using hb i
  have he (i) (v : J ⊕ Unit → ℕ) : read (R i) v =
      read (fun j => A j i) (fun j => v (.inl j)) - v (.inr ())*b i := by
    simp [R,read,Fintype.sum_sum_type,sub_eq_add_neg,mul_comm]
  let z : J ⊕ Unit → ℕ := Sum.elim x (fun _ => m)
  have hz : Kernel R z := by
    intro i
    rw [he]
    exact sub_eq_zero.mpr (h.2 i)
  obtain ⟨v,hv,_,hp,hv'⟩ := hs.rays.hit z hz (.inr ()) h.1
  rw [Fintype.card_sum,Fintype.card_unit] at hv'
  refine ⟨fun j => v (.inl j),v (.inr ()),⟨hp,fun i => ?_⟩,fun j => hv' _,hv' _⟩
  have h₀ := hv i
  rw [he] at h₀
  exact sub_eq_zero.mp h₀

theorem strict_slack {x : I → ℕ} (ha : Fits M A) (hm : 1 ≤ M)
    (hx : ∀ j, 0 ≤ read (A j) x) {k : J} (hk : 0 < read (A k) x) :
    ∃ u, (∀ j, 0 ≤ read (A j) u) ∧ 0 < read (A k) u ∧
      Bounded (box (Fintype.card I+Fintype.card J) (Fintype.card J) M) u := by
  classical
  let z : I ⊕ J → ℕ := Sum.elim x fun j => (read (A j) x).toNat
  have hz : Kernel (slacks A) z := by
    intro j
    rw [read_slacks]
    change read (A j) x - ((read (A j) x).toNat : ℤ) = 0
    rw [Int.toNat_of_nonneg (hx j),sub_self]
  have hs : Fits M (slacks A) := by
    rintro j (i|i)
    · exact ha j i
    simp only [slacks,Sum.elim_inr]
    split <;> simp [hm]
  have hp : 0 < z (.inr k) := by
    change 0 < (read (A k) x).toNat
    omega
  obtain ⟨v,hv,_,hv₀,hv₁⟩ := hs.rays.hit z hz (.inr k) hp
  rw [Fintype.card_sum] at hv₁
  have he (j) : read (A j) (fun i => v (.inl i)) = v (.inr j) :=
    sub_eq_zero.mp ((read_slacks A j v).symm.trans (hv j))
  exact ⟨fun i => v (.inl i),fun j => (Int.natCast_nonneg _).trans (he j).ge,
    (show (0 : ℤ) < v (.inr k) by exact_mod_cast hv₀).trans_le (he k).ge,
    fun i => hv₁ _⟩

end VASS.Linear
