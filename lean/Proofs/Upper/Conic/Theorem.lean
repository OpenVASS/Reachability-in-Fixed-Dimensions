import Proofs.Upper.Conic.Eliminate
import Proofs.Upper.Conic.Basic

namespace VASS.Linear

open Ordered Finset

theorem few_terms : FewTerms := by
  rintro E _ _ _ P _ ⟨I,fi,v,a,hv,ha,rfl⟩
  obtain ⟨t,b,_,hc,hb,he⟩ := Conic.sparse univ v a (fun i _ => ha i)
  let e := (Fintype.equivFin ↥t).symm
  refine ⟨Fintype.card t,by simpa using hc,fun i => v (e i),fun i => b (e i),
    fun _ => hv _,fun i => hb _ (e i).2,?_⟩
  rw [← sum_finset_coe] at he
  exact (e.sum_comp fun i : t => b i • v i).trans he

namespace Selection

theorem variation_smul {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (x : Stock d) :
    variation (a • x) = a • variation x := by
  ext
  simp [variation,abs_mul,abs_of_nonneg ha]

theorem untested : Untested := by
  intro d I s v
  let w (i : I) : Stock d × Stock d := (v i,variation (v i))
  obtain ⟨t,a,ht,hc,ha,he⟩ := Conic.sparse s w (fun _ => 1) (fun _ _ => zero_le_one)
  simp only [one_smul] at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  rw [Prod.fst_sum,Prod.fst_sum] at h₁
  rw [Prod.snd_sum,Prod.snd_sum] at h₂
  refine ⟨t,a,ht,?_,ha,h₁,?_⟩
  · simpa [Stock,Module.finrank_prod,Module.finrank_pi,two_mul] using hc
  · refine Eq.trans ?_ h₂
    exact sum_congr rfl fun i hi => variation_smul (ha _ hi) (v i)

end Selection
end VASS.Linear
