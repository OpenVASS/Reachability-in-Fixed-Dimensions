import Proofs.Upper.MiddlePayment.Reserve

/-! The unchanged prefix, the two merged sections and the replaced
suffix account for every original movement. Only restoration of the
tested entrance matters for the legality of the suffix. -/

namespace VASS.Linear.Ledger

open Ordered Selection

theorem middle_payment : MiddlePayment := by
  intro d X I f S C T R D cs ds es vs x h z w a b p q v r t
    hd hr hu hf ha hb hp hq h₀ hs hc hv hz hg ho
  have h₁ := Middle.outside ho
  have hw := Middle.cover h₀ hz h₁
  have hz' : Paid T x w := hw.first.first.mono (fun i hi => by
    rw [Pi.sub_apply]
    exact sub_le_self _ (hv.supply.start hi))
  obtain ⟨a',he,ha'⟩ := ha.add hv.early
  have ha₀ := he.paid hw.first.last hv.supply
  rw [sub_add_eq_add_sub,sub_add_cancel] at ha₀
  obtain ⟨_,b',_,hb',_,_,hb₀,hb₁,_⟩ :=
    pay_small f S C T D cs es (x+(w++a').sum) p q b hu hf hp hq hb hs
      (Middle.carried hd hr hz hv.supply he hc) (Middle.funded h₀ h₁ hv.supply he hg)
  have htot : (w++a'++b').sum = (w++a++b++p++q).sum + r.sum := by
    simp only [List.sum_append,he.total,hb₁.1]
    ac_rfl
  have hmid := (hz'.append ha₀).append hb₀
  refine ⟨a',b',ha',hb',hmid,htot,?_,?_⟩
  · apply ((Preserves.refl _).append hv.preserve).trans
    apply Preserves.trans (q := w++(a++r)++(b++p++q)++t)
    · constructor
      · simp only [List.sum_append]
        ac_rfl
      simp only [expense_append]
      exact le_of_eq (by ac_rfl)
    exact (((Preserves.refl w).append he.preserves).append hb₁).append (Preserves.refl t)
  intro y hy hh
  apply (hmid.mono hy).append
  apply hv.tail.mono
  intro i hi
  rw [htot,← add_assoc,Pi.add_apply,Pi.add_apply]
  exact add_le_add (hh _ hi) le_rfl

end VASS.Linear.Ledger
