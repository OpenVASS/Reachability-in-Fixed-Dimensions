import Statements.CardSelection
import Proofs.Upper.AffineBase.Theorem
import Proofs.Upper.AffineWord.Theorem

/-! Adjoin every movement invisible to the waiting rows. The waiting
projection stays fixed. The enlarged silent space admits a unit basis,
and changing tests have a common strictly positive direction. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {U E n' : ℕ} {J : Finset (Fin d)}

theorem unit_space (hd : d ≤ L) : SmallSpace (⊤ : Space d) L := by
  let u : Fin d → Fin d → ℤ := fun i j => if j = i then 1 else 0
  refine ⟨Set.range u,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ j
    have := j.isLt
    by_cases h : j = i <;> simp [u,h]
    omega
  apply top_unique
  intro x _
  have he : ∑ i, x i • liftRow (u i) = x := by
    funext j
    simp [Finset.sum_apply,liftRow,u]
  rw [← he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_,Set.mem_range_self i,rfl⟩))

theorem all_silent (H : Space d) (W : Finset (Fin d)) :
    ∃ Z ≥ H, rankOn Z W = rankOn H W ∧ silentSpace Z W = silentSpace ⊤ W := by
  let V := silentSpace ⊤ W
  let Z := H ⊔ V
  refine ⟨Z,le_sup_left,le_antisymm ?_ (rankOn_le le_sup_left W),?_⟩
  · apply dim_le
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨u,hu,by rw [map_add,mask_zero.mpr ht.2,add_zero]⟩
  exact le_antisymm (fun _ hx => ⟨Submodule.mem_top,hx.2⟩)
    (fun _ hx => ⟨(show V ≤ Z from le_sup_right) hx,hx.2⟩)

theorem card_frame (sc : Scene G A H L) (ho : OfferedList G A a b m)
    (hp : Ledger.Paid T x m) :
    ∃ D ⊆ T, ∃ Z y, Scene G A Z L ∧ rankOn Z A.waiting = rankOn H A.waiting ∧
      SmallKernel (silentSpace Z A.waiting) L ∧
      (∃ z ∈ silentSpace Z A.waiting, Available D z) ∧
      y ∈ silentSpace Z A.waiting ∧ Ledger.Paid D y m ∧
      (∀ i ∈ D, y i = x i) ∧ FreeOrder (T \ D) x m := by
  obtain ⟨D,hd,Y,y,hy,hp',_,hy',⟨z,hz,hz'⟩,hpay,he,hfree⟩ :=
    with_opening T A.waiting (silent_offers sc.space ho) hp
  obtain ⟨Z,hzY,hr,hw⟩ := all_silent Y A.waiting
  refine ⟨D,hd,Z,y,sc.extend (hy.trans hzY),hr.trans hp',?_,
    ⟨z,⟨hzY hz.1,hz.2⟩,hz'⟩,⟨hzY hy'.1,hy'.2⟩,hpay,he,hfree⟩
  rw [hw]
  exact ⟨⊤,_,unit_space sc.dim,rfl⟩

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
