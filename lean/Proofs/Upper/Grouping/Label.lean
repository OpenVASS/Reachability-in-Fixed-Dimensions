import Proofs.Upper.Grouping.Band

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g b : Price d} {x y : Stock d}

variable {s : ℕ} {C : Finset (Stock d)} {Z : Fin s → Set (Stock d)}
    {r : Fin s → Price d} {i j k : Fin s} {S : Finset (Fin s)}

abbrev Label (H : Space d) (C : Finset (Stock d)) :=
  Bool ⊕ ↥(C.powersetCard (dimension H - 1))

def Names (H : Space d) (C : Finset (Stock d)) (f : Price d) : Label H C → Prop
  | .inl true => Above H f ∧ dimension (faceSpace H f) + 1 = dimension H
  | .inl false => Below H f ∧ dimension (faceSpace H f) + 1 = dimension H
  | .inr b => Mixed H f ∧ wall H f = Submodule.span ℝ (b.val : Set (Stock d))

theorem select_effects {U : Set (Stock d)} (hl : U ⊆ C) (he : dimension (Submodule.span ℝ U) + 1 =
    dimension H) :
    ∃ b ∈ C.powersetCard (dimension H - 1), Submodule.span ℝ U = Submodule.span ℝ (b : Set _) := by
  classical
  obtain ⟨S,hS,hspan,hli⟩ := exists_linearIndependent ℝ U
  have hsub : S ⊆ C := hS.trans hl
  letI : Fintype S := (C.finite_toSet.subset hsub).fintype
  have hd : dimension (Submodule.span ℝ S) = S.toFinset.card :=
    finrank_span_set_eq_card (s := S) (show LinearIndepOn ℝ id S from hli)
  rw [hspan] at hd
  refine ⟨S.toFinset,Finset.mem_powersetCard.mpr ⟨?_,by omega⟩,?_⟩
  · exact fun _ hx => hsub (Set.mem_toFinset.mp hx)
  · rw [Set.coe_toFinset,hspan]

theorem Catalogue.name (h : Catalogue H C Z r) (hi : Full H (Z i) (r i)) :
    ∃ b, Names H C (r i) b := by
  rcases hi with ⟨hm,he⟩ | ⟨ha | hb,he⟩
  · have h₀ := (h.active i).dimension_eq
    have hwall : zeroSpan (Z i) (r i) = wall H (r i) :=
      equal_space (zeroSpan_le (h.members i)) (by omega)
    obtain ⟨b,hb,hspan⟩ := select_effects (H := H) (C := C)
      (U := {x ∈ Z i | evaluate (r i) x = 0}) (fun _ hx => h.listed i hx.1) he
    exact ⟨.inr ⟨b,hb⟩,hm,hwall.symm.trans hspan⟩
  · exact ⟨.inl true,ha,he⟩
  · exact ⟨.inl false,hb,he⟩

theorem Catalogue.shared (h : Catalogue H C Z r) {b : Label H C}
    (hi : Names H C (r i) b) (hj : Names H C (r j) b) :
    Aligned H (r i) (r j) := by
  rcases b with (_ | _) | b
  · exact h.weak_pair (.inr ⟨hi.1,hj.1⟩) hi.2 hj.2
  · exact h.weak_pair (.inl ⟨hi.1,hj.1⟩) hi.2 hj.2
  · have hw : wall H (r i) = wall H (r j) := hi.2.trans hj.2.symm
    exact ⟨1,zero_lt_one,fun x hx => by rw [h.mixed_eq hi.1 hw _ hx,one_mul]⟩

end VASS.Linear.Grouping
