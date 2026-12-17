import Statements.PairReturn
import Proofs.Upper.SharedVisit.Budget
import Proofs.Upper.PlanarTests.Transfer
import Proofs.Upper.RangeService.Theorem

/-! The positive residual is bounded by the possible positive movement
of the old list. It vanishes if signs on the retained tests force the
same signs on the omitted tests of the letter. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain Outer

variable {d P K L a b i j h M N n : ℕ} {G : List (Arc d)} {A : Chunk d} {C : Visit d P}
  {H : Space d} {I : Letter d P} {D R : Finset (Fin d)} {x y c : Stock d}
  {m p q u v r s t : List (Stock d)} {α β δ ε : ℝ}
  {cs ds us vs : List (Visit d P)} {Ω : Finset (Letter d P)}

theorem InsideAllowance.of_sign
    (h : ∀ v, I.admits v → (∀ i ∈ R, v i ≤ 0) → ∀ i ∈ D, v i ≤ 0) :
    InsideAllowance I D R p 0 := by
  intro v hv _ hs i hi
  exact h _ hv hs i (Finset.mem_sdiff.mp hi).1

theorem InsideAllowance.of_bound
    (hc : ∀ i ∈ D \ R, expense p i + p.sum i ≤ 2*c i) :
    InsideAllowance I D R p c := by
  intro z _ hb _ i hi
  obtain ⟨u,h⟩ := hb
  have he := h.2 i
  have hs := congrFun h.1 i
  simp only [List.sum_append,List.sum_singleton,Pi.add_apply] at hs
  simp only [expense_append,expense_cons,expense_nil,Pi.add_apply,
    add_zero,Selection.variation] at he
  linarith only [hs,he,hc i hi,(abs_le.mp (abs_sum u i)).1,le_abs_self (z i)]

theorem exact_budget (I : Letter d P) (h : Preserves p q) : Budget I p q := by
  have e : p.sum - q.sum = 0 := by rw [h.1,sub_self]
  rw [Budget,e]
  refine ⟨Conic.zero _,h.trans ?_⟩
  constructor
  · simp
  intro i
  simp [expense_append,expense_cons,expense_nil,Selection.variation]

theorem select_budget (hb : Budget I p q) (he : Preserves q u) : Budget I p u :=
  hb.trans (exact_budget I he)

theorem paid_except (hf : FreeOrder (D \ R) x p) (hb : Budget I p q)
    (hp : Ledger.Paid R x q) : Ledger.Paid D x q := by
  intro u hu i hi
  by_cases h : i ∈ R
  · exact hp _ hu _ h
  exact (hf.replace hb.2).paid.first _ hu _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)

theorem paid_join (hy : ∀ i ∈ D, 0 ≤ y i)
    (hs : ∀ i ∈ D, (p.sum-u.sum) i ≤ c i)
    (hp : Ledger.Paid D (x+c) u) (hq : Ledger.Paid D (x+p.sum+y) v) :
    Ledger.Paid D (x+(c+y)) (u++v) := by
  refine (hp.mono ?_).append (hq.mono ?_)
  · intro i hi
    simp only [Pi.add_apply]
    linarith only [hy i hi]
  intro i hi
  have h := hs i hi
  simp only [Pi.add_apply,Pi.sub_apply] at h ⊢
  linarith only [h]

end VASS.Ordinary.Raw.Terminal.Redemption
