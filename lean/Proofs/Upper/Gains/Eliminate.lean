import Proofs.Upper.Gains.Interpolate
import Proofs.Upper.Gains.Rows

/-! Gordan's alternative over the integers by finite elimination.
The test set may grow during the induction. Earlier inequalities are
kept in the eligibility predicate on combinations of original rows. -/

namespace VASS.Linear.Gordan

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ}

theorem solve (h : ¬ ∃ y, Obstructs A y) (s : Finset J) (R : Finset (I → ℕ)) :
    ∃ x, ∀ y ∈ R, eligible A s y → 0 < tally A x y := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty =>
    refine ⟨fun _ => 0,fun y _ hy => ?_⟩
    exact (h ⟨y,hy.1,fun j => hy.2 j (by simp)⟩).elim
  | @insert j s _ ih =>
    let T := R ∪ (R ×ˢ R).image (fun p => mix (A j) p.1 p.2)
    obtain ⟨x,hx⟩ := ih T
    let U := R.filter (eligible A (insert j s))
    have hb (y) (hy : y ∈ U) (he : read (A j) y ≤ 0) : 0 < tally A x y :=
      hx y (Finset.mem_union_left _ (Finset.mem_filter.mp hy).1)
        ((Finset.mem_filter.mp hy).2.remove he)
    have hg (y) (hy : y ∈ U) (hp : 0 < read (A j) y)
        (z) (hz : z ∈ U) (hn : read (A j) z < 0) :
        tally A x y * read (A j) z < read (A j) y * tally A x z := by
      obtain ⟨hy',gy⟩ := Finset.mem_filter.mp hy
      obtain ⟨hz',gz⟩ := Finset.mem_filter.mp hz
      have he : mix (A j) y z ∈ T := Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(y,z),Finset.mem_product.mpr ⟨hy',hz'⟩,rfl⟩)
      have h₀ := hx _ he (gy.combine gz hp hn)
      rw [tally_mix _ _ hp hn,neg_mul,mul_comm (read (A j) z)] at h₀
      omega
    obtain ⟨r,t,he⟩ := interpolate hb hg
    refine ⟨fun k => r*x k + t*basis j k,fun y hy gy => ?_⟩
    rw [tally_step]
    exact he y (Finset.mem_filter.mpr ⟨hy,gy⟩)

theorem gains_of_no_price (h : ¬ ∃ y, Obstructs A y) : ∃ x, Gains A x := by
  classical
  obtain ⟨x,hx⟩ := solve h Finset.univ (Finset.univ.image (basis (J := I)))
  refine ⟨x,fun i => ?_⟩
  have e := hx (basis i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    ⟨⟨i,by simp [basis]⟩,fun k hk => (hk (Finset.mem_univ k)).elim⟩
  simpa only [tally,read_basis] using e

theorem transpose (A : J → I → ℤ) (x : J → ℕ) (y : I → ℕ) :
    tally A x y = read (fun i => read (fun j => A j i) x) y := by
  simp only [tally,read,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end VASS.Linear.Gordan

namespace VASS.Linear

theorem gain_alternative : GainAlternative := by
  intro I J _ _ A
  refine ⟨?_,Gordan.gains_of_no_price⟩
  rintro ⟨x,hx⟩ ⟨y,⟨i,hi⟩,hy⟩
  have he : Gordan.tally A x y ≤ 0 := Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonpos_of_nonneg (hy j) (Int.natCast_nonneg _)
  rw [Gordan.transpose] at he
  apply he.not_gt
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hx k).le (Int.natCast_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hx i) (by exact_mod_cast hi)⟩

end VASS.Linear
