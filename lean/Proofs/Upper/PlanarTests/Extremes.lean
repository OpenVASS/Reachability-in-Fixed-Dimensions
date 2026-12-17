import Statements.PlanarTests
import Proofs.Upper.TestRedemption.Projection
import Proofs.Upper.FreshSigns.Line
import Proofs.Upper.ReleaseCuts.First

/-! Normalize each evaluation by the positive direction. On a plane the
normalized evaluations are affine functions of a single slope. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {a v : Stock d} {j : Fin d}

namespace Planar

theorem rank_two (ha : a ∈ H) (hp : Available R a) (hv : v ∈ H)
    (hi : i ∈ R) (hj : j ∈ R) (he : v i / a i < v j / a j) : 2 ≤ rankOn H R := by
  by_contra! h
  rcases (show rankOn H R = 0 ∨ rankOn H R = 1 by omega) with h₀ | h₁
  · have hz : H.map (mask R) = ⊥ := Submodule.finrank_eq_zero.mp h₀
    have hm : mask R a ∈ H.map (mask R) := ⟨_,ha,rfl⟩
    rw [hz] at hm
    exact (hp.2 i hi).ne' (mask_zero.mp (by simpa using hm) i hi)
  obtain ⟨k,hk,u,_,hu,hf⟩ := positive_line ha hp h₁
  apply he.ne
  rw [hf _ hv i hi,hf _ ha i hi,hf _ hv j hj,hf _ ha j hj,
    mul_div_mul_right _ _ (hu i hi).ne',mul_div_mul_right _ _ (hu j hj).ne']

theorem affine (ha : a ∈ H) (hp : Available T a) (hv : v ∈ H) (hx : x ∈ H)
    (hi : i ∈ T) (hj : j ∈ T) (hij : v i / a i < v j / a j)
    (hr : rankOn H T ≤ 2) :
    ∃ b c : ℝ, ∀ k ∈ T, x k = (b * (v k / a k) + c) * a k := by
  let R : Finset (Fin d) := {i,j}
  have hs : R ⊆ T := Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  have hp' : Available R a := ⟨hp.1,fun k hk => hp.2 k (hs hk)⟩
  have hl := rank_two ha hp' hv (by simp [R]) (by simp [R]) hij
  have hd := (rank_iff (H := H) hs).mp (le_antisymm (rankOn_mono H hs) (hr.trans hl))
  let b := (x j / a j - x i / a i) / (v j / a j - v i / a i)
  let c := x i / a i - b * (v i / a i)
  let y := b • v + c • a
  have hy : y ∈ H := H.add_mem (H.smul_mem _ hv) (H.smul_mem _ ha)
  have hy' (k) (hk : k ∈ T) : y k = (b * (v k / a k) + c) * a k := by
    simp only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      div_mul_cancel₀ _ (hp.2 k hk).ne']
  have hb : b * (v j / a j - v i / a i) = x j / a j - x i / a i :=
    div_mul_cancel₀ _ (sub_pos.mpr hij).ne'
  have he : ∀ k ∈ R, x k = y k := by
    intro k hk
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with hk | hk <;> subst k
    · rw [hy' _ hi,show b * (v i / a i) + c = x i / a i by unfold c;ring,
        div_mul_cancel₀ _ (hp.2 _ hi).ne']
    · rw [hy' _ hj,show b * (v j / a j) + c = x j / a j by unfold c;linarith,
        div_mul_cancel₀ _ (hp.2 _ hj).ne']
  exact ⟨b,c,fun k hk => (hd x hx y hy he k hk).trans (hy' k hk)⟩

theorem extremes (ha : a ∈ H) (hp : Available T a) (hv : v ∈ H)
    (hi : i ∈ T) (hj : j ∈ T) (hij : v i / a i < v j / a j)
    (hlo : ∀ k ∈ T, v i / a i ≤ v k / a k) (hhi : ∀ k ∈ T, v k / a k ≤ v j / a j)
    (hr : rankOn H T ≤ 2) : Sufficient H {i,j} T := by
  intro x hx he k hk
  obtain ⟨b,c,hb⟩ := affine ha hp hv hx hi hj hij hr
  have hn (l) (hl : l ∈ T) (hl' : l ∈ ({i,j} : Finset (Fin d))) :
      0 ≤ b * (v l / a l) + c := by
    apply nonneg_of_mul_nonneg_left _ (hp.2 _ hl)
    rw [← hb l hl]
    exact he l hl'
  rw [hb k hk]
  apply mul_nonneg _ (hp.2 k hk).le
  rcases le_total 0 b with h | h
  · exact (hn i hi (by simp)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hlo k hk) h) le_rfl)
  · exact (hn j hj (by simp)).trans
      (add_le_add (mul_le_mul_of_nonpos_left (hhi k hk) h) le_rfl)

end Planar

theorem planar_tests : PlanarTests := by
  intro d H T hr hs
  obtain ⟨a,ha,hp⟩ := hs
  by_cases hn : T.Nonempty
  · by_cases h : ∃ v ∈ H, ∃ i ∈ T, ∃ j ∈ T, v i / a i < v j / a j
    · obtain ⟨v,hv,i,hi,j,hj,hij⟩ := h
      obtain ⟨l,hl,hlo⟩ := T.exists_min_image (fun k => v k / a k) hn
      obtain ⟨u,hu,hhi⟩ := T.exists_max_image (fun k => v k / a k) hn
      have hlu : v l / a l < v u / a u := (hlo _ hi).trans_lt (hij.trans_le (hhi _ hj))
      refine ⟨{l,u},Finset.insert_subset hl (Finset.singleton_subset_iff.mpr hu),?_,fun _ => ⟨l,by simp⟩,
        Planar.extremes ha hp hv hl hu hlu hlo hhi hr⟩
      exact (Finset.card_insert_le ..).trans (by simp)
    · obtain ⟨j,hj⟩ := hn
      refine ⟨{j},by simp [hj],by simp,fun _ => ⟨j,by simp⟩,?_⟩
      intro x hx hh i hi
      have hl : x j / a j ≤ x i / a i := le_of_not_gt (fun hlt =>
        h ⟨x,hx,i,hi,j,hj,hlt⟩)
      have h₀ := (div_nonneg (hh j (by simp)) (hp.2 _ hj).le).trans hl
      simpa using (le_div_iff₀ (hp.2 _ hi)).mp h₀
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,Finset.Subset.refl _,by simp,id,fun _ _ h => h⟩

end VASS.Ordinary.Raw.Terminal.Redemption
