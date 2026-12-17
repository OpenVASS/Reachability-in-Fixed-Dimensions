import Statements.PeakPayment
import Proofs.Upper.MiddlePayment.Theorem
import Proofs.Upper.PartialAdvance.Theorem

/-! A separate old peak on each rising coordinate suffices. The ratio
on the omitted coordinates is charged against the old suffix entrance. -/

namespace VASS.Linear.Ledger

open Ordered Selection

theorem peak_payment : PeakPayment := by
  obtain ⟨c,hc⟩ := partial_advance
  refine ⟨c,fun d n M => ?_⟩
  intro E
  obtain ⟨hE,hadv⟩ := hc d n M
  refine ⟨hE,?_⟩
  intro X I f S C T R D cs ds es vs x h w a b p q v α s C₁ C₂
    hd hr hu hf ha hb hp hq h₀ hs he hm hn hv hds hva hvp hα hα' hmass hw hcost ho hj
  obtain ⟨r,t,ha₀,_,_,hg⟩ := hadv f S C T R vs ds h v α hr hm hn hv hds hva hvp hα hα'
  let z := α • lending T R h
  have hz (i) (hi : i ∈ R) : z i = 0 := by
    have hh : i ∉ T \ R := fun h => (Finset.mem_sdiff.mp h).2 hi
    simp [z,lending,hh]
  have hb₀ (i) (hi : i ∈ T \ R) : expense (w++a++b++p++q) i + z i ≤ x i := by
    apply le_trans _ (ho _ hi)
    rw [List.append_assoc (w++a++b),expense_append,Pi.add_apply,add_mul]
    have hh : z i = α*h i := by simp [z,lending,hi]
    rw [hh]
    exact add_le_add (add_le_add ((le_travel (Finset.mem_univ _) _).trans hw)
      ((le_travel (Finset.mem_univ _) _).trans hcost)) le_rfl
  have hgain (i) (hi : i ∈ R \ D) : expense (p++q) i ≤ r.sum i := by
    obtain ⟨u,hu,hj'⟩ := hj i hi
    have he' : (0:ℝ) < E := by exact_mod_cast (show 0 < E by omega)
    have hh : E * (E*C₂+1)*s ≤ E * (E * r.sum i + α * mass R h) :=
      hj'.trans (hg u hu i (Finset.mem_sdiff.mp hi).1)
    rw [mul_assoc,add_mul,mul_assoc,one_mul] at hh
    have hl := le_of_mul_le_mul_left hh he'
    have hl' : α * mass R h ≤ s :=
      (mul_le_of_le_one_left (mass_nonneg (T := R) (x := h) (fun _ hi =>
        hvp.start (hr hi))) hα').trans hmass
    apply ((le_travel (Finset.mem_univ _) _).trans hcost).trans
    apply le_of_mul_le_mul_left _ he'
    linarith only [hl,hl']
  obtain ⟨a',b',hready⟩ := middle_payment f S C T R D cs ds es vs x h z w a b p q v r t
    hd hr hu hf ha hb hp hq h₀ hs he ha₀ hz hgain hb₀
  exact ⟨r,t,a',b',ha₀,hready⟩

end VASS.Linear.Ledger
