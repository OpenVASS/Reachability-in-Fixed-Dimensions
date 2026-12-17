import Proofs.Upper.TestRedemption.Projection
import Proofs.Upper.StockLedger.Paid

/-! A formal reservation cancels in the whole space if the retained tests
determine all movements. At an intermediate level the same calculation
requires agreement only on the tests of its parent. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}

theorem Exchanges.lift (he : Exchanges H R u v) (h : Determines H R D) :
    Exchanges H D u v := by
  induction he with
  | nil => exact .nil
  | cons hh _ ih => exact .cons ⟨hh.1,hh.2.1,h _ hh.1 _ hh.2.1 hh.2.2⟩ ih

theorem Exchanges.on_tests (he : Exchanges H D u v) (hi : i ∈ D) :
    u.sum i = v.sum i ∧ expense u i = expense v i := by
  induction he with
  | nil => exact ⟨rfl,rfl⟩
  | cons hh _ ih =>
    simp only [List.sum_cons,expense_cons,Pi.add_apply,variation,
      hh.2.2 i hi,ih.1,ih.2,and_self]

theorem Exchanges.identical (he : Exchanges H D u v) (hs : Supported D H) : u = v := by
  induction he with
  | nil => rfl
  | cons hh _ ih => exact congrArg₂ List.cons (supported_inj hs hh.1 hh.2.1 hh.2.2) ih

theorem Account.from_preserves (hp : Preserves p q) : Account H D p q :=
  ⟨[],[],.nil,by simpa using hp⟩

theorem Account.lift (hp : Account H R p q) (h : Determines H R D) :
    Account H D p q := by
  obtain ⟨u,v,he,hb⟩ := hp
  exact ⟨u,v,he.lift h,hb⟩

theorem Account.on_tests (hp : Account H D p q) (hi : i ∈ D) :
    q.sum i = p.sum i ∧ expense q i ≤ expense p i := by
  obtain ⟨u,v,he,hb⟩ := hp
  obtain ⟨hs,hv⟩ := he.on_tests hi
  have h₁ := congrFun hb.1 i
  have h₂ := hb.2 i
  rw [List.sum_append,List.sum_append,Pi.add_apply,Pi.add_apply,hs] at h₁
  rw [expense_append,expense_append,Pi.add_apply,Pi.add_apply,hv] at h₂
  exact ⟨add_right_cancel h₁,le_of_add_le_add_right h₂⟩

theorem Account.cancel (hp : Account H D p q) (hs : Supported D H) : Preserves p q := by
  obtain ⟨u,v,he,hb⟩ := hp
  obtain rfl := he.identical hs
  obtain ⟨ht,hv⟩ := hb
  rw [List.sum_append,List.sum_append] at ht
  rw [expense_append,expense_append] at hv
  exact ⟨add_right_cancel ht,fun i => le_of_add_le_add_right (hv i)⟩

theorem Account.restore (hp : Account H D p q) (hq : Paid R x q)
    (hf : FreeOrder (D \ R) x p) : Paid D x q := by
  intro v hv i hi
  by_cases hr : i ∈ R
  · exact hq v hv i hr
  obtain ⟨he,hl⟩ := hp.on_tests hi
  have h := hf i (Finset.mem_sdiff.mpr ⟨hi,hr⟩)
  linarith only [debit hv i,he,hl,h]

theorem test_redemption : TestRedemption := by
  intro d H R D hr
  refine ⟨rank_iff hr,?_⟩
  intro he x p q hp hq hf
  have ha := hp.lift ((rank_iff hr).mp he)
  exact ⟨ha.restore hq hf,fun _ hi => ha.on_tests hi,ha.cancel⟩

end VASS.Ordinary.Raw.Terminal.Redemption
