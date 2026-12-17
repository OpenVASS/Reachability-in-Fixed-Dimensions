import Proofs.Upper.PartialAdvance.Repaid

/-! Send a collection of outstanding movements to one later pool.
The intermediate word retains every original position. -/

namespace VASS.Linear.Ledger

open Ordered Selection

theorem pool_credit : PoolCredit := by
  obtain ⟨c,hc⟩ := partial_advance
  refine ⟨c,fun d n M => ?_⟩
  intro E
  obtain ⟨hE,ha⟩ := hc d n M
  refine ⟨hE,?_⟩
  intro X I f S U C T R cs ds es fs x z p q e w m y v α h b
    hr hm hn hs hd hv hp hα hα' he hq hw he' hy hu hf hz hl hc hk
  obtain ⟨r,t,ha,_,_,hg⟩ := ha f S C T R cs ds h v α hr hm hn hs hd hv hp hα hα'
  obtain ⟨w',hwr,hw'⟩ := hw.add ha.early
  obtain ⟨_,y',_,_,hy',_,hy'₀,hy'₁⟩ := stock_ledger f U C es fs e y hu hf he' hy
  refine ⟨r,t,w',y',ha,hwr,hw',hy',hy'₀,?_,?_⟩
  · have hs : q.sum+e.sum = p.sum := by simpa using he.1
    have hw₀ : Paid T (x+q.sum-b) w := by
      intro u hu i hi
      have hh := hl u hu i hi
      rw [← hs,Pi.add_apply,Pi.add_apply] at hh
      rw [Pi.sub_apply,Pi.add_apply]
      linarith only [hh]
    have hw₁ := hwr.paid hw₀ ha.supply
    rw [sub_add_cancel] at hw₁
    have hm₁ : Paid T (x+(q++w').sum) m := by
      intro u hu i hi
      have hh := ha.repaid hE hg hi (hc u hu i hi)
      simp only [List.sum_append,← hs,Pi.add_apply] at hh
      simp only [List.sum_append,hwr.total,Pi.add_apply]
      linarith only [hh]
    have hy₁ : Paid T (x+(p++w++m).sum+r.sum-z) y := by
      intro u hu i hi
      have hh := ha.repaid hE hg hi (hk u hu i hi)
      rw [Pi.sub_apply,Pi.add_apply]
      linarith only [hh]
    have hy₂ := hy'₁ T _ z hy₁ hz
    have hstart : x+(p++w++m).sum+r.sum-z+z-e.sum = x+(q++w'++m).sum := by
      rw [sub_add_cancel,sub_eq_iff_eq_add]
      simp only [List.sum_append,hwr.total,← hs]
      ac_rfl
    rw [hstart] at hy₂
    apply (((hq.append hw₁).append hm₁).append hy₂).append
    have hend : x+(q++w'++m++y').sum = h+r.sum := by
      simp only [h,List.sum_append,hwr.total,hy'₀.1,← hs]
      ac_rfl
    rw [hend]
    exact ha.tail
  · apply ((((he.append (Preserves.refl w)).append (Preserves.refl m)).append
      (Preserves.refl y)).append ha.preserve).trans
    apply Preserves.trans (q := q++(w++r)++m++(e++y)++t)
    · constructor
      · simp only [List.sum_append]
        ac_rfl
      simp only [expense_append]
      exact le_of_eq (by ac_rfl)
    exact ((((Preserves.refl q).append hwr.preserves).append (Preserves.refl m)).append
      hy'₀).append (Preserves.refl t)

end VASS.Linear.Ledger
