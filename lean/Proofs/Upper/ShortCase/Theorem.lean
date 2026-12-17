import Proofs.Upper.ShortCase.Rule
import Proofs.Upper.Supplied.Theorem

namespace VASS.Ordinary.Raw.Reward

open Bounds Chain

theorem short_test : ShortTest := by
  intro a e t
  obtain ⟨u,hu⟩ := short_rule
  obtain ⟨v,hv⟩ := shallow_cost u
  obtain ⟨w,hw⟩ := Price.log_test
  have h := (elementary_start (id : ℕ → ℕ)).elementary a
  have h₀ := h.elementary u
  obtain ⟨b,hb⟩ := (h.elementary v).pair (((h.add h₀).add h₀).elementary w)
  refine ⟨b,?_⟩
  intro d J L π i j k σ hL hd hj hk _ _ hS hshort
  let M := elementary a L
  have hM : L ≤ M := (Nat.le_add_right ..).trans (elementary_ge ..)
  have hj' := hj.mono hM
  rcases hu _ _ _ _ _ _ _ _ (hL.trans_le hM) (hd.trans hM) hj' hS hshort with hs | hlarge
  · exact (hv J M (hd.trans hM) hj' hk.le hs).enlarge (hb L).1
  have h₁ : 0 < elementary u M := (hL.trans_le hM).trans_le
    ((Nat.le_add_right ..).trans (elementary_ge ..))
  exact (hw J π M _ _ (hd.trans hM) hj'.length hj'.updates hk.le hS.proper hj.run h₁
    hlarge).enlarge (hb L).2

theorem distant_implication : DistantImplication := by
  obtain ⟨a,e₀,ha⟩ := branch_implication
  refine ⟨a,e₀,?_⟩
  intro e t he
  rw [← ha e t he]
  exact ⟨fun h => ⟨short_test a e t,h⟩,And.right⟩

end VASS.Ordinary.Raw.Reward
