import Proofs.Upper.StockCredit.Balance

/-! Prefix safety up to the paying pool. Different retained sets need not
be nested. After each piece the next nominal stock is still available. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {c b : Stock d} {f g s t a m u' v' p' q' r' : List (Stock d)}
    {α β : ℝ}

namespace Clients

theorem cover (h : Clients H D x p q c α u v) :
    0 ≤ c ∧ mass Finset.univ c ≤ α := by
  induction h with
  | nil => exact ⟨le_rfl,(mass_zero _).le⟩
  | cons h _ _ _ ih =>
    refine ⟨add_nonneg (reserve_nonneg _ _ _ _) ih.1,?_⟩
    rw [mass_add]
    exact add_le_add (reserve_mass ..) ih.2

theorem bounds (h : Clients H D x p q c α u v) (hi : i ∈ D) :
    |q.sum i - p.sum i| ≤ c i ∧ expense q i ≤ expense p i + c i := by
  induction h with
  | nil => simp
  | @cons R x p q f g u v p' q' c α s t he _ _ _ ih =>
    obtain ⟨h₁,h₂⟩ := he.bounds hi
    simp only [List.sum_append,expense_append,Pi.add_apply]
    rw [add_sub_add_comm,add_add_add_comm (expense p i)]
    exact ⟨(abs_add_le _ _).trans (add_le_add h₁ ih.1),add_le_add h₂ ih.2⟩

theorem paid (h : Clients H D x p q c α u v) : Paid D (x+c) q := by
  induction h with
  | nil x hx =>
    intro w hw i hi
    obtain rfl := List.eq_nil_of_prefix_nil hw
    simpa using hx i hi
  | @cons R x p q f g u v p' q' c α s t he hq hp ht ih =>
    apply Paid.append
    · rw [← add_assoc]
      exact (he.paid hq hp).mono (fun i _ => le_add_of_nonneg_right (ht.cover.1 i))
    apply ih.mono
    intro i hi
    simp only [Pi.add_apply]
    linarith only [(abs_le.mp (he.bounds hi).1).1]

theorem book (h : Clients H D x p q c α u v) : Preserves (p++u) (q++v) := by
  induction h with
  | nil => exact .refl _
  | @cons R x p q f g u v p' q' c α s t he _ _ _ ih =>
    have hh := he.balance.append ih
    unfold Preserves at hh ⊢
    simp only [List.sum_append,expense_append] at hh ⊢
    rw [add_add_add_comm q.sum,add_add_add_comm p.sum,
      add_add_add_comm (expense q),add_add_add_comm (expense p)]
    exact hh

end Clients
end VASS.Ordinary.Raw.Terminal.Redemption
