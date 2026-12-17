import Proofs.Upper.Grouping.Label

namespace VASS.Linear.Grouping
open Ordered

variable {d : ℕ} {H K : Space d} {f g b : Price d} {x y : Stock d}

variable {s : ℕ} {C : Finset (Stock d)} {Z : Fin s → Set (Stock d)}
    {r : Fin s → Price d} {i j k : Fin s} {S : Finset (Fin s)}

def First (H : Space d) (Z : Fin s → Set (Stock d)) (r : Fin s → Price d) (i : Fin s) :=
  Full H (Z i) (r i) ∧ ∀ j, Full H (Z j) (r j) → Aligned H (r i) (r j) → i ≤ j

theorem First.unique (hi : First H Z r i) (hj : First H Z r j)
    (h : Aligned H (r i) (r j)) : i = j :=
  le_antisymm (hi.2 j hj.1 h) (hj.2 i hi.1 h.symm)

theorem First.disjoint (hi : First H Z r i) (hj : First H Z r j)
    (hne : i ≠ j) : Disjoint (band H r i) (band H r j) := by
  apply Set.disjoint_left.mpr
  intro k hik hjk
  exact hne (hi.unique hj (Aligned.trans hik (Aligned.symm hjk)))

theorem first_exists (hi : Full H (Z i) (r i)) :
    ∃ j, First H Z r j ∧ i ∈ band H r j := by
  classical
  let good (j : Fin s) := Full H (Z j) (r j) ∧ Aligned H (r j) (r i)
  let A := Finset.univ.filter good
  have hmem (j : Fin s) : j ∈ A ↔ good j := by simp [A]
  have hne : A.Nonempty := ⟨i,(hmem i).mpr ⟨hi,Aligned.refl _ _⟩⟩
  obtain ⟨j,hj,hmin⟩ := A.exists_min_image id hne
  obtain ⟨hf,ha⟩ := (hmem j).mp hj
  refine ⟨j,⟨hf,fun k hk h => hmin k ((hmem k).mpr ⟨hk,h.symm.trans ha⟩)⟩,ha⟩

theorem Catalogue.bound (h : Catalogue H C Z r)
    (hs : ∀ j ∈ S, First H Z r j) :
    S.card ≤ C.card.choose (dimension H - 1) + 2 := by
  have labels (j : ↥S) := h.name (hs j.val j.property).1
  let code (j : ↥S) := (labels j).choose
  have hinj : Function.Injective code := by
    intro i j he
    apply Subtype.ext
    have hi : Names H C (r i.val) (code i) := (labels i).choose_spec
    have hj : Names H C (r j.val) (code j) := (labels j).choose_spec
    rw [he] at hi
    exact (hs i.val i.property).unique (hs j.val j.property) (h.shared hi hj)
  have hc := Fintype.card_le_of_injective code hinj
  simpa only [Label,Fintype.card_coe,Fintype.card_sum,Fintype.card_bool,
    Finset.card_powersetCard,add_comm] using hc

end VASS.Linear.Grouping
