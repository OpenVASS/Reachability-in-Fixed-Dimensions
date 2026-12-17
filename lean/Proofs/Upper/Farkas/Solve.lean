import Proofs.Upper.Farkas.Weak

/-! A feasible scaled system of weak inequalities in nonnegative
variables, provided no nonnegative combination contradicts it. -/

namespace VASS.Linear.Farkas

open Gordan

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {b : I → ℤ}

theorem solve (h : ∀ y, (∀ j, read (A j) y ≤ 0) → read b y ≤ 0)
    (s : Finset J) (R : Finset (I → ℕ)) :
    ∃ x, ∃ m : ℕ, 0 < m ∧ ∀ y ∈ R, eligible A s y → 0 ≤ margin A b x m y := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty =>
    refine ⟨fun _ => 0,1,by decide,fun y _ hy => ?_⟩
    have e := h y (fun j => hy.2 j (by simp))
    simpa [margin,tally,read_zero] using e
  | @insert j s _ ih =>
    let T := R ∪ (R ×ˢ R).image (fun p => mix (A j) p.1 p.2)
    obtain ⟨x,m,hm,hx⟩ := ih T
    let U := R.filter (eligible A (insert j s))
    have hb (y) (hy : y ∈ U) (he : read (A j) y ≤ 0) : 0 ≤ margin A b x m y :=
      hx y (Finset.mem_union_left _ (Finset.mem_filter.mp hy).1)
        ((Finset.mem_filter.mp hy).2.remove he)
    have hg (y) (hy : y ∈ U) (hp : 0 < read (A j) y)
        (z) (hz : z ∈ U) (hn : read (A j) z < 0) :
        margin A b x m y * read (A j) z ≤ read (A j) y * margin A b x m z := by
      obtain ⟨hy',gy⟩ := Finset.mem_filter.mp hy
      obtain ⟨hz',gz⟩ := Finset.mem_filter.mp hz
      have he : mix (A j) y z ∈ T := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(y,z),Finset.mem_product.mpr ⟨hy',hz'⟩,rfl⟩)
      have h₀ := hx _ he (gy.combine gz hp hn)
      rw [margin_mix _ _ hp hn,neg_mul,mul_comm (read (A j) z)] at h₀
      omega
    obtain ⟨r,t,hr,he⟩ := weak_step hb hg
    refine ⟨fun k => r*x k + t*basis j k,r*m,Nat.mul_pos hr hm,fun y hy gy => ?_⟩
    rw [margin_step]
    exact he y (Finset.mem_filter.mpr ⟨hy,gy⟩)

theorem dominate (h : ∀ y, (∀ j, read (A j) y ≤ 0) → read b y ≤ 0) :
    ∃ x, ∃ m : ℕ, 0 < m ∧ ∀ i, (m : ℤ)*b i ≤ read (fun j => A j i) x := by
  classical
  obtain ⟨x,m,hm,hx⟩ := solve h Finset.univ (Finset.univ.image (basis (J := I)))
  refine ⟨x,m,hm,fun i => ?_⟩
  have e := hx (basis i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    ⟨⟨i,by simp [basis]⟩,fun k hk => (hk (Finset.mem_univ k)).elim⟩
  simpa only [margin,tally,read_basis,sub_nonneg] using e

end VASS.Linear.Farkas
