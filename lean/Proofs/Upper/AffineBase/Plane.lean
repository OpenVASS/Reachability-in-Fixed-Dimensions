import Proofs.Upper.AffineBase.Stock

/-! Adjoining one stock does not change the waiting projection.
The rank seen on any set of stock tests goes up by at most one. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}
variable {i₀ : Fin d} {Z : Space d}

theorem one_column (H : Space d) (y : Stock d) (W T : Finset (Fin d)) (hy : ∀ i ∈ W, y i = 0) :
    ∃ Z : Space d, H ≤ Z ∧ y ∈ silentSpace Z W ∧ rankOn Z W = rankOn H W ∧
      rankOn (silentSpace Z W) T ≤ rankOn (silentSpace H W) T + 1 := by
  by_cases hn : y = 0
  · subst y
    exact ⟨H,le_rfl,(silentSpace H W).zero_mem,rfl,Nat.le_succ _⟩
  let L := Submodule.span ℝ ({y} : Set (Stock d))
  let Z := H ⊔ L
  have hz : H ≤ Z := le_sup_left
  have h₁ : dimension Z ≤ dimension H+1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq H L
    have h₁ : Module.finrank ℝ L = 1 := finrank_span_singleton hn
    unfold dimension Z
    omega
  have he : rankOn Z W = rankOn H W := by
    apply le_antisymm _ (rankOn_le hz W)
    apply dim_le
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ht
    exact ⟨u,hu,by rw [map_add,map_smul,mask_zero.mpr hy,smul_zero,add_zero]⟩
  have hy' : y ∈ Z := (show L ≤ Z from le_sup_right) (Submodule.subset_span (Set.mem_singleton y))
  refine ⟨Z,hz,⟨hy',hy⟩,he,?_⟩
  have h₂ := dim_le (show silentSpace (silentSpace H W) T ≤ silentSpace (silentSpace Z W) T
    from fun _ h => ⟨⟨hz h.1.1,h.1.2⟩,h.2⟩)
  have := rank_sum H W
  have := rank_sum Z W
  have := rank_sum (silentSpace H W) T
  have := rank_sum (silentSpace Z W) T
  omega

theorem with_opening (T W : Finset (Fin d)) (hm : ∀ v ∈ m, v ∈ silentSpace H W)
    (hp : Ledger.Paid T x m) :
    ∃ D ⊆ T, ∃ (Z : Space d) (y : Stock d), H ≤ Z ∧ rankOn Z W = rankOn H W ∧
      rankOn (silentSpace Z W) D ≤ rankOn (silentSpace H W) T + 1 ∧
      y ∈ silentSpace Z W ∧ (∃ z ∈ silentSpace Z W, Available D z) ∧
      Ledger.Paid D y m ∧ (∀ i ∈ D, y i = x i) ∧ FreeOrder (T \ D) x m := by
  let D := changing T m
  have hd : D ⊆ T := fun _ h => (changes_iff.mp h).1
  obtain ⟨k,hk,v,hv,hpos⟩ := sum_high (Finset.Subset.refl D) hm hp
  let y : Stock d := fun i => if i ∈ D then x i else |v i|
  have hy : ∀ i ∈ W, y i = 0 := by
    intro i hi
    have he : i ∉ D := by
      intro h
      obtain ⟨_,u,hu,hne⟩ := changes_iff.mp h
      exact hne ((hm _ hu).2 _ hi)
    simp [y,he,hv.2 i hi]
  obtain ⟨Z,hz,hy',he,hr⟩ := one_column H y W D hy
  have heq : ∀ i ∈ D, y i = x i := fun i hi => if_pos hi
  refine ⟨D,hd,Z,y,hz,he,hr.trans (Nat.succ_le_succ (rankOn_mono _ hd)),hy',?_,
    (hp.sub hd).mono (fun i hi => (heq i hi).ge),heq,idle_paid hp⟩
  let K := silentSpace Z W
  have hs : v ∈ K := ⟨hz hv.1,hv.2⟩
  refine ⟨_,K.add_mem (K.smul_mem k hy') hs,?_,?_⟩
  · intro i
    change 0 ≤ k*y i + v i
    by_cases hi : i ∈ D
    · rw [heq i hi]
      exact (hpos _ hi).le
    rw [show y i = |v i| from if_neg hi]
    linarith only [neg_le_abs (v i),le_mul_of_one_le_left (abs_nonneg (v i)) hk]
  intro i hi
  change 0 < k*y i + v i
  rw [heq i hi]
  exact hpos _ hi

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
