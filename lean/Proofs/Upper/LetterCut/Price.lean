import Statements.LetterCut
import Proofs.Upper.SplitResidual.Theorem
import Proofs.Upper.SupplyStock.Gain
import Proofs.Upper.FailedSelection.Lists

/-! Apply the residual split to a singleton. The part with zero
retained projection cannot improve any omitted test. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d P K E a b : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R D : Finset (Fin d)} {i : Fin d} {x y z : Stock d}
    {p q r t u v w : List (Stock d)} {I : Letter d P} {C : Visit d P} {B : ℝ}


theorem letter_price : LetterPrice := by
  obtain ⟨c,hc⟩ := split_residual
  refine ⟨c,?_⟩
  intro d P I T R E h z hz i hi
  have ha : Assigned id Letter.generates [I] [z] := .cons hz .nil
  obtain ⟨q,r,hs⟩ := hc d 1 (columnBound d P) id Letter.generates R ∅ [I] [z]
    (Finset.empty_subset _) (letter_columns d P) le_rfl ha (by simp)
  have hr : I.admits r.sum := by
    cases hs.large with
    | cons hu ht =>
      cases ht
      simpa using hu
  have hz' := h _ hr hs.zero i hi
  have hs' := hs.together.total
  rw [List.sum_singleton] at hs'
  have ht := hs.cost
  rw [List.sum_singleton] at ht
  apply le_trans _ ht
  rw [hs',Pi.add_apply]
  exact (add_le_of_nonpos_right hz').trans (((le_abs_self _).trans (abs_sum q i)).trans
    (le_travel (Finset.mem_univ i) q))

theorem NoGain.subsum (hv : C.Valid G A) (hs : v ⊆ C.moves) : C.letter.admits v.sum := by
  induction v with
  | nil => exact Conic.zero _
  | cons z v ih =>
    obtain ⟨ht,hs⟩ := List.cons_subset.mp hs
    obtain ⟨k,hl,hr,ho⟩ := hv.source.mem ht
    rw [List.sum_cons]
    exact (hv.include_moves k hl hr _ ho).add (ih hs)

theorem NoGain.suffix_mass (hr : R ⊆ T) (hp : Ledger.Paid T x p)
    (hb : ∀ u, u <+: p → mass R (x+u.sum) ≤ B) (he : p = u++v) :
    mass R (variation v.sum) ≤ 2*B := by
  have hu : u <+: p := ⟨v,he.symm⟩
  have h₀ := hb u hu
  have h₁ := hb _ (List.prefix_refl _)
  have hm : mass R (variation v.sum) ≤ mass R ((x+p.sum)+(x+u.sum)) := by
    apply mass_le
    intro i hi
    have hq := hp.finish (hr hi)
    have hz := hp _ hu i (hr hi)
    simp only [he,List.sum_append,Pi.add_apply,variation] at hq ⊢
    exact abs_le.mpr ⟨by linarith only [hq],by linarith only [hz]⟩
  rw [mass_add] at hm
  linarith only [hm,h₀,h₁]

end VASS.Ordinary.Raw.Terminal.Retain
