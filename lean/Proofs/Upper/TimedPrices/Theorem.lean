import Proofs.Upper.TimedPrices.Enlarge
import Mathlib.Data.Real.Archimedean

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}

/-- Choose the finite support before specifying the substitute lists.
Only the enlarged finite programs need dual certificates. -/
theorem timed_prices : TimedPrices := by
  intro n I J _ _ P η h₀ hp hη
  let S : Set ℝ := {t | ∃ (K : Type) (_ : Fintype K) (v : K → Step n I J)
    (x : K → ℝ), Plan P v x ∧ cost v x n = t}
  have hs : S.Nonempty := by
    obtain ⟨K,fi,v,x,h⟩ := hp
    exact ⟨_,K,fi,v,x,h,rfl⟩
  have hb : BddBelow S := by
    use 0
    rintro _ ⟨K,fi,v,x,h,rfl⟩
    simp only [cost,if_pos (Fin.isLt _)]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h.nonneg k) (h₀ _ (h.legal k))
  obtain ⟨_,⟨K,fi,v,x,h,rfl⟩,he⟩ :=
    exists_lt_of_csInf_lt hs (lt_add_of_pos_right _ hη)
  refine ⟨K,fi,v,x,h,?_⟩
  intro D fd w hw
  have hu := h.enlarge hw
  have hl (z) (hz : Plan P (Sum.elim v w) z) : sInf S ≤ cost (Sum.elim v w) z n :=
    csInf_le hb ⟨K ⊕ D,inferInstance,_,z,hz,rfl⟩
  obtain ⟨m,a,hc⟩ := finite_certificate hu hl (by rw [cost_extend]; exact he.le)
  obtain ⟨hm,hj⟩ := hc.restrict
  exact ⟨m,a,hm,hj,price_nonneg hm.cuts,price_antitone hm.cuts,h.gap_le hm⟩

end VASS.Linear.Timeline
