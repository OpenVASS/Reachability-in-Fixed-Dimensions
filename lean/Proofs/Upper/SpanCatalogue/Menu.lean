import Statements.SpanCatalogue
import Proofs.Upper.Equations.Selection
import Proofs.Upper.Normals.Levels
import Proofs.Upper.FaceBound.Charge

/-! For each space of codimension one, an equation for that space
must be active on the ambient space. Use the same equation at all
occurrences of the space, independently of the chosen cycle basis. -/

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d L : ℕ} {H K : Space d}

theorem WallLabel.exists_row (hs : SmallSpace K (L*L)) (hk : K ≤ H)
    (hr : dimension K + 1 = dimension H) : ∃ f, WallLabel H K f L := by
  obtain ⟨A,ha,hd⟩ := small_equations K (L*L) hs
  have hact : ∃ j, Active H (A j) := by
    by_contra h
    have hle : H ≤ K := by
      intro v hv
      apply (hd v).mpr
      intro j
      by_contra hn
      exact h ⟨j,v,hv,hn⟩
    have := dim_le hle
    omega
  obtain ⟨j,hj⟩ := hact
  have hsub : K ≤ wall H (A j) := fun v hv => mem_wall.mpr ⟨hk hv,(hd v).mp hv j⟩
  have he : wall H (A j) = K :=
    (equal_space hsub (by have := hj.dimension_eq; omega)).symm
  refine ⟨A j,hj,ha j,he,?_,?_⟩
  · intro x y
    rw [← he,mem_wall,evaluate_sub,sub_eq_zero]
  · rintro M E B x hm ⟨r,hb,hx⟩ hz
    obtain ⟨T,ht,hs⟩ := new_levels H (A j) M _ hm hj (ha j)
    rw [← he]
    exact ⟨T r (read (A j) x),hs _ _ _ _ hb hz,(ht _ _ _).mpr ⟨hx,price_mark _ _⟩⟩

theorem wall_menu (H : Space d) (S : Finset (Space d)) (L : ℕ) :
    ∃ N, WallMenu H S N L := by
  classical
  let valid := fun K : Space d => SmallSpace K (L*L) ∧ K ≤ H ∧ dimension K + 1 = dimension H
  have hx : ∀ K, ∃ f, valid K → WallLabel H K f L := by
    intro K
    by_cases h : valid K
    · obtain ⟨f,hf⟩ := WallLabel.exists_row h.1 h.2.1 h.2.2
      exact ⟨f,fun _ => hf⟩
    · exact ⟨0,fun hv => (h hv).elim⟩
  choose u hu using hx
  let N := (S.filter valid).image u
  have same : ∀ f ∈ N, wall H f ∈ S ∧ WallLabel H (wall H f) f L ∧ u (wall H f) = f := by
    intro f hf
    obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨hk,hv⟩ := Finset.mem_filter.mp hK
    have h := hu K hv
    rw [h.space]
    exact ⟨hk,h,rfl⟩
  refine ⟨N,Finset.card_image_le.trans (Finset.card_filter_le _ _),?_,?_,?_⟩
  · exact fun f hf => ⟨(same f hf).1,(same f hf).2.1⟩
  · intro f hf g hg he
    exact (same f hf).2.2.symm.trans ((congrArg u he).trans (same g hg).2.2)
  · intro K hk hs hle hr
    have hv : valid K := ⟨hs,hle,hr⟩
    exact ⟨u K,Finset.mem_image.mpr ⟨K,Finset.mem_filter.mpr ⟨hk,hv⟩,rfl⟩,hu K hv⟩

end VASS.Ordinary.Raw.Terminal
