import Statements.UniformQuiet
import Statements.PolarPayment
import Proofs.Upper.SparePayment.Selection
import Proofs.Upper.ReadingBlock.Reserve

/-! Regroup the movements at the original component visits. This
supplies the pooling property at every interior position and leaves
the floor and the bound on travel unchanged. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Retain

theorem uniform_quiet (hu : UniformPhysical) (hw : FloorPayment) : UniformQuiet := by
  obtain ⟨u,hu,hK⟩ := hu
  obtain ⟨v,_,test⟩ := VisitTest.create
  intro b c
  obtain ⟨a,ha,hcap⟩ := spare_cost u c 0 v
  obtain ⟨f,g,h⟩ := hw b a
  refine ⟨f+1+1,g,?_⟩
  intro d r G H J C n L P s h₀ U hd hp hd' hp' hl hg hm hJ hresp hr hs late T
  have h₂ : 2 ≤ r := by omega
  let K := selectionCost u 3 1 L
  have hk : 1 ≤ K := (show 1 ≤ L+u by omega).trans (selectionCost.ge ..)
  have ht : VisitTest G C P (fun w => selectionCost a r 1 (L+s+w)) := by
    apply Alphabet.relax_test (test G H C L P s r hd' hp' hl late.letters.1 hg
      late.good.run late.good.entry (fun _ he => hresp _ (late.waiting he)) late.projected.le h₂)
    · exact fun _ _ he => selectionCost.mono le_rfl le_rfl le_rfl (Nat.add_le_add_left he _)
    exact fun w => selectionCost.mono ha le_rfl le_rfl le_rfl
  have bound : BoundUpdates G L := fun z hz i => (late.letters.1 z hz i).trans hp'
  have hret := fun D => hK G C D P L hd' hp' hl bound
  refine ⟨K,hk,(hret T).forget,?_⟩
  intro R p q hR hi hj' D e μ i l x cs hv hn hx hpay hquiet
  by_cases hcs : cs = []
  · subst cs
    cases hv
    exact Alphabet.Ask.nil (fun _ hd => hpay.start hd)
  obtain ⟨h₃,h₄,_⟩ := hcap d P L hd' hp'
  obtain ⟨A,ha,hf,ht'⟩ := hquiet.control hpay hk hn
  obtain ⟨ds,hds,hpools,hh,he⟩ := regroup hl late.good.run late.letters hv (hv.nonnil hcs)
  rw [← he] at hpay hf ht'
  have ask := h G H J C n L P s h₀ U K hd hp hd' hp' hl hg hm hJ hresp hr hs late hk
    h₃ hret ht R p q hR hi hj' i l x ds A hds hpools hh hx hpay ha hf
      (ht'.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₄) ha))
  have h' := ask.widen (ν:=fun w => selectionCost (f+1) r e (L+s+w))
    (fun _ => selectionCost.mono (Nat.le_succ f) le_rfl le_rfl le_rfl)
  exact h'.regroup h₂ (Nat.succ_pos _) (Nat.succ_pos _) hh he hcs

end VASS.Ordinary.Raw.Terminal.Outer
