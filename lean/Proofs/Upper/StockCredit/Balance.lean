import Statements.StockCredit
import Proofs.Upper.TestRedemption.Account
import Proofs.Upper.OmitTests.Mass

/-! The pending debit and the loss at exit use the same allowance.
The cost on each retained coordinate is zero. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {c b : Stock d} {f g s t a m u' v' p' q' r' : List (Stock d)}
    {α β : ℝ}

theorem reserve_nonneg (D R : Finset (Fin d)) (u v : List (Stock d)) :
    0 ≤ reserveCost D R u v := by
  intro i
  rw [reserveCost,mask_apply]
  split
  · exact add_nonneg (expense_nonneg u i) (expense_nonneg v i)
  exact le_rfl

theorem reserve_mass (D R : Finset (Fin d)) (u v : List (Stock d)) :
    mass Finset.univ (reserveCost D R u v) ≤
      travel Finset.univ u + travel Finset.univ v := by
  unfold travel
  rw [← mass_add]
  apply mass_le
  intro i _
  rw [reserveCost,mask_apply]
  split
  · exact le_rfl
  exact add_nonneg (expense_nonneg u i) (expense_nonneg v i)

theorem Receipt.on_tests (h : Receipt H D R p q f g u v) (hi : i ∈ R) :
    q.sum i = p.sum i ∧ expense q i ≤ expense p i := by
  have hf := h.free.on_tests (h.subset hi)
  have hu := h.limited.on_tests hi
  have hs := congrFun h.balance.1 i
  have ht := h.balance.2 i
  simp only [List.sum_append,expense_append,Pi.add_apply,hf.1,hf.2,hu.1,hu.2] at hs ht
  exact ⟨add_right_cancel hs,le_of_add_le_add_right ht⟩

theorem Receipt.on_older (h : Receipt H D R p q f g u v) (hi : i ∈ D) :
    q.sum i + v.sum i = p.sum i + u.sum i ∧
      expense q i + expense v i ≤ expense p i + expense u i := by
  have hf := h.free.on_tests hi
  have hs := congrFun h.balance.1 i
  have ht := h.balance.2 i
  simp only [List.sum_append,expense_append,Pi.add_apply,hf.1,hf.2] at hs ht
  exact ⟨by linarith only [hs],by linarith only [ht]⟩

theorem Receipt.bounds (h : Receipt H D R p q f g u v) (hi : i ∈ D) :
    |q.sum i - p.sum i| ≤ reserveCost D R u v i ∧
      expense q i ≤ expense p i + reserveCost D R u v i := by
  by_cases hr : i ∈ R
  · obtain ⟨he,hv⟩ := h.on_tests hr
    rw [he,sub_self,abs_zero]
    have hc : 0 ≤ reserveCost D R u v i := reserve_nonneg D R u v i
    exact ⟨hc,hv.trans (le_add_of_nonneg_right hc)⟩
  obtain ⟨he,hv⟩ := h.on_older hi
  rw [reserveCost,mask_apply,if_pos (Finset.mem_sdiff.mpr ⟨hi,hr⟩),Pi.add_apply]
  refine ⟨?_,by linarith only [hv,show 0 ≤ expense v i from expense_nonneg v i]⟩
  rw [show q.sum i - p.sum i = u.sum i - v.sum i by linarith only [he]]
  exact (abs_sub _ _).trans (add_le_add (abs_sum u i) (abs_sum v i))

theorem Receipt.paid (h : Receipt H D R p q f g u v)
    (hq : Paid R x q) (hp : FreeOrder (D \ R) x p) :
    Paid D (x+reserveCost D R u v) q := by
  intro t ht i hi
  by_cases hr : i ∈ R
  · exact (hq t ht i hr).trans
      (add_le_add (le_add_of_nonneg_right (show 0 ≤ reserveCost D R u v i from
        reserve_nonneg D R u v i)) le_rfl)
  obtain ⟨h₁,h₂⟩ := h.bounds hi
  rw [Pi.add_apply]
  linarith only [(abs_le.mp h₁).1,h₂,debit ht i,hp i (Finset.mem_sdiff.mpr ⟨hi,hr⟩)]

end VASS.Ordinary.Raw.Terminal.Redemption
