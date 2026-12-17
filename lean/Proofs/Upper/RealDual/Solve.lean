import Proofs.Upper.RealDual.Coordinate
import Mathlib.Data.Finset.Prod

namespace VASS.Linear.Program

open Matrix

variable {I J : Type} [Fintype I] [Fintype J] {A : Matrix I J ℝ} {b y z : I → ℝ}
    {c x w : J → ℝ} {s : Finset J} {R : Finset (I → ℝ)} {r t u : ℝ} {i : I} {j : J}

theorem solve (h : ∀ y, Prices A 0 y → y ⬝ᵥ b ≤ 0)
    (s : Finset J) (R : Finset (I → ℝ)) :
    ∃ x, 0 ≤ x ∧ ∀ y ∈ R, Eligible A s y → y ⬝ᵥ (b - A *ᵥ x) ≤ 0 := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty =>
    refine ⟨0,le_rfl,fun y _ hy => ?_⟩
    simpa using h y ⟨hy.1,fun j => hy.2 j (by simp)⟩
  | @insert j s _ ih =>
    let T := R ∪ (R ×ˢ R).image (fun p => mix A j p.1 p.2)
    obtain ⟨x,hx,hs⟩ := ih T
    let U := R.filter (Eligible A (insert j s))
    let u (y) := (y ᵥ* A) j
    let v (y) := y ⬝ᵥ (b - A *ᵥ x)
    have hb (y) (hy : y ∈ U) (hc : u y ≤ 0) : v y ≤ 0 := by
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hy
      refine hs y (Finset.mem_union_left _ hm) ⟨he.1,?_⟩
      intro k hk
      by_cases hg : k = j
      · exact hg.symm ▸ hc
      exact he.2 k (by simp [hk,hg])
    have hc (y) (hy : y ∈ U) (hp : 0 < u y) (z) (hz : z ∈ U)
        (hn : u z < 0) : u y * v z ≤ v y * u z := by
      obtain ⟨hy',gy⟩ := Finset.mem_filter.mp hy
      obtain ⟨hz',gz⟩ := Finset.mem_filter.mp hz
      have he : mix A j y z ∈ T := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(y,z),Finset.mem_product.mpr ⟨hy',hz'⟩,rfl⟩)
      have h₀ := hs _ he (gy.mix gz hp hn)
      rw [mix,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at h₀
      unfold u v
      linarith only [h₀]
    obtain ⟨t,ht,ht'⟩ := coordinate hb hc
    refine ⟨x+Pi.single j t,?_,?_⟩
    · intro k
      change 0 ≤ x k + (Pi.single j t : J → ℝ) k
      by_cases he : k = j
      · subst k
        rw [Pi.single_eq_same]
        exact add_nonneg (hx j) ht
      rw [Pi.single_eq_of_ne he,add_zero]
      exact hx k
    intro y hy he
    have hl := ht' _ (Finset.mem_filter.mpr ⟨hy,he⟩)
    rw [mulVec_add,← sub_sub,dotProduct_sub,dotProduct_mulVec y A (Pi.single j t),
      dotProduct_single,mul_comm,sub_nonpos]
    exact hl

theorem weak (hx : Feasible A b x) (hy : Prices A c y) : y ⬝ᵥ b ≤ c ⬝ᵥ x := by
  apply (dotProduct_le_dotProduct_of_nonneg_left hx.2 hy.1).trans
  rw [dotProduct_mulVec]
  exact dotProduct_le_dotProduct_of_nonneg_right hy.2 hx.1

theorem alternative : Alternative := by
  classical
  intro I J _ _ A b
  constructor
  · rintro ⟨x,hx⟩ y hy
    simpa using weak hx hy
  intro h
  let u (i : I) : I → ℝ := Pi.single i 1
  obtain ⟨x,hx,h⟩ := solve h Finset.univ (Finset.univ.image u)
  refine ⟨x,hx,fun i => ?_⟩
  have hu : 0 ≤ u i := by
    intro k
    by_cases he : k = i <;> simp [u,he]
  have hg := h (u i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    ⟨hu,fun k hk => (hk (Finset.mem_univ _)).elim⟩
  simpa only [u,single_dotProduct,one_mul,Pi.sub_apply,sub_nonpos] using hg

end VASS.Linear.Program
