import Proofs.Upper.Minors.Relation
import Proofs.Upper.Linear.Rays

/-! On a support-minimal solution hitting i, any signed relation
with a positive entry must have a positive i-th entry. Otherwise
subtract the largest nonnegative multiple, clearing denominators.
The resulting support is strictly smaller and still hits i. -/

namespace VASS.Linear.Minor

variable {I J : Type} [Fintype I] {A : J → I → ℤ} {x : I → ℕ} {i : I}

def Minimal (A : J → I → ℤ) (i : I) (x : I → ℕ) :=
  Kernel A x ∧ 0 < x i ∧
    ∀ y, Kernel A y → 0 < y i → (∀ k, x k = 0 → y k = 0) →
      (support x).card ≤ (support y).card

theorem minimize (hx : Kernel A x) (hi : 0 < x i) :
    ∃ v, Minimal A i v ∧ ∀ k, x k = 0 → v k = 0 := by
  classical
  have ex : ∃ n, ∃ u, Kernel A u ∧ 0 < u i ∧ (∀ k, x k = 0 → u k = 0) ∧
      (support u).card = n := ⟨_,x,hx,hi,fun _ e => e,rfl⟩
  obtain ⟨v,hv,hp,hs,he⟩ := Nat.find_spec ex
  refine ⟨v,⟨hv,hp,fun y hy hy' hs' => ?_⟩,hs⟩
  rw [he]
  exact Nat.find_min' ex ⟨y,hy,hy',fun k e => hs' k (hs k e),rfl⟩

theorem Minimal.positive (h : Minimal A i x) {z : I → ℤ}
    (hz : ∀ j, ∑ k, A j k * z k = 0) (hs : ∀ k, x k = 0 → z k = 0)
    (hp : ∃ k, 0 < z k) : 0 < z i := by
  by_contra! hi
  obtain ⟨k,hk,hr⟩ := least_ratio x hp
  let y := fun j => (z k*x j - (x k : ℤ)*z j).toNat
  have he (j) : (y j : ℤ) = z k*x j - (x k : ℤ)*z j :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hr j))
  have hy : Kernel A y := kernel_difference h.1 hz he
  have h₀ (j) (hj : x j = 0) : y j = 0 := by simp [y,hj,hs j hj]
  have h₁ : 0 < y i := by
    have e := mul_pos hk (show (0 : ℤ) < x i by exact_mod_cast h.2.1)
    have g := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg (x k)) hi
    have := he i
    omega
  have h₂ : 0 < x k := Nat.pos_of_ne_zero fun e => hk.ne' (hs k e)
  have h₃ : y k = 0 := by simp [y,mul_comm (z k)]
  exact (support_drop h₀ h₂ h₃).not_ge (h.2.2 y hy h₁ h₀)

theorem Minimal.orient (h : Minimal A i x) {z : I → ℤ}
    (hz : ∀ j, ∑ k, A j k * z k = 0) (hs : ∀ k, x k = 0 → z k = 0)
    (hp : ∃ k, 0 < z k) : (∀ k, 0 ≤ z k) ∧ 0 < z i := by
  have hi := h.positive hz hs hp
  refine ⟨fun j => ?_,hi⟩
  by_contra! hj
  have hg := h.positive (z := fun k => -z k)
    (fun a => by simp only [mul_neg,Finset.sum_neg_distrib,hz,neg_zero])
    (fun k e => by simp [hs k e]) ⟨j,neg_pos.mpr hj⟩
  dsimp only at hg
  omega

end VASS.Linear.Minor
