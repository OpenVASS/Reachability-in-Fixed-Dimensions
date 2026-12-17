import Proofs.Upper.SidePayment.Collect
import Proofs.Upper.RetainStock.Pay

/-! The first complete section receives the early residuals. Its own
selected list and early residuals are pooled together. Its late
residuals stay outstanding alongside those of the initial visits. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer

variable {d P n K L a b i j h N B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {H : Space d} {D S R : Finset (Fin d)} {I : Letter d P} {C : Visit d P}
    {x y z w v : Stock d} {p q u r s t m g f : List (Stock d)}
    {cs ds es us vs bs : List (Visit d P)} {Ω : Finset (Letter d P)} {α β δ ε : ℝ}

theorem Pass.pay_first (h : Pass D S x ε us ds p q t)
    (h' : Pass D S (x+(moves us).sum) ε vs es g f m)
    (hu : Greedy.Uses Visit.letter Ω us) (hv : Greedy.Full Visit.letter Ω vs)
    (hx : ∀ i ∈ D \ S, ((us.length+vs.length:ℕ):ℝ) * ε ≤ x i) :
    ∃ u, Assigned Visit.letter Letter.generates vs u ∧
      Ledger.Paid D x (moves ds++u) ∧ FreeOrder (D \ S) x (moves ds) ∧
      Preserves (moves (us++vs)) ((moves ds++u)++(q++f)) := by
  obtain ⟨_,u,_,_,ha,_,he,hpay⟩ := stock_ledger _ _ _ _ _ _ _ hu hv h.first h'.direct
  have hq : Ledger.Paid S (x+(moves us).sum+0-p.sum) u :=
    hpay _ _ _ h'.paidPool (by simpa using fun i hi => (h.signs i hi).1)
  have hs : Ledger.Paid S x (moves ds++u) := by
    apply h.paid.append
    apply hq.mono
    intro i hi
    rw [add_zero,← h.old.1,List.sum_append,List.sum_append]
    simp only [Pi.sub_apply,Pi.add_apply]
    have hn : 0 ≤ expense q i := expense_nonneg q i
    linarith only [(h.signs i hi).2,hn]
  have hc : Preserves ((moves ds++p)++(moves es++g)) (moves ds++u) := by
    apply ((Preserves.refl _).append h'.pool).trans
    rw [List.append_assoc]
    exact (Preserves.refl _).append he
  have hf : FreeOrder (D \ S) x (moves ds++u) := by
    refine FreeOrder.replace ?_ hc
    intro i hi
    have hb := hx i hi
    rw [Nat.cast_add] at hb
    rw [expense_append,List.sum_append,Pi.add_apply,Pi.add_apply]
    linarith only [h.early i hi,h'.early i hi,hb]
  refine ⟨u,ha,hf.restore (.refl _) hs,?_,?_⟩
  · intro i hi
    have hh := hf i hi
    rw [expense_append,List.sum_append,Pi.add_apply,Pi.add_apply] at hh
    linarith only [hh,(abs_le.mp (abs_sum u i)).2]
  rw [moves_append]
  exact (Retain.shuffle h.old h'.old).trans (hc.append (.refl _))

theorem Pass.waiting (h : Pass D S x ε us ds p q t)
    (h' : Pass D S y ε vs es g f m) :
    (∀ i ∈ S, expense (q++f) i + (q++f).sum i ≤ 0) ∧
    ∀ i ∈ D \ S, expense (q++f) i + (q++f).sum i ≤ 2*(((us.length+vs.length:ℕ):ℝ)*ε) := by
  constructor
  · intro i hi
    rw [expense_append,List.sum_append,Pi.add_apply,Pi.add_apply]
    linarith only [(h.signs i hi).2,(h'.signs i hi).2]
  intro i hi
  rw [expense_append,List.sum_append,Pi.add_apply,Pi.add_apply,Nat.cast_add]
  linarith only [h.late i hi,h'.late i hi]

end VASS.Ordinary.Raw.Terminal.Redemption
