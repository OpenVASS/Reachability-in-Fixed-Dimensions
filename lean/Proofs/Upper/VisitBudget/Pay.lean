import Proofs.Upper.VisitBudget.Rows

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {j : Fee d P} {a₀ : PriceCode d P} {s₀ : Row d}

@[simp] theorem spent_nil (I : Letter d P) : spent I [] = 0 := by
  funext j
  rcases j with a|i|i <;> simp [spent,evaluate]

theorem spent_append (I : Letter d P) (p q : List (Stock d)) :
    spent I (p++q) = spent I p + spent I q := by
  funext j
  rcases j with a|i|i
  · simp [spent,evaluate_add]
  · simp only [spent,List.sum_append,expense_append,Sum.elim_inr,Sum.elim_inl,Pi.add_apply]
    abel
  · simp only [spent,List.sum_append,expense_append,Sum.elim_inr,Pi.add_apply]
    abel

theorem spent_nonneg (h : I.admits p.sum) : 0 ≤ spent I p := by
  rintro (a|i|i)
  · exact row_nonneg h a
  · change 0 ≤ expense p i + p.sum i
    linarith only [(abs_le.mp (Ledger.abs_sum p i)).1]
  exact sub_nonneg.mpr (abs_le.mp (Ledger.abs_sum p i)).2

theorem residual (p q : List (Stock d)) (i : Fin d) :
    expense (q++[p.sum-q.sum]) i = expense q i + |p.sum i-q.sum i| := by
  rw [expense_append,expense_cons,expense_nil,add_zero]
  rfl

theorem budget_iff : Budget I p q ↔ spent I q ≤ spent I p := by
  constructor
  · rintro ⟨hm,he⟩ (a|i|i)
    · have h := row_nonneg hm a
      rw [evaluate_sub] at h
      exact sub_nonneg.mp h
    · change expense q i + q.sum i ≤ expense p i + p.sum i
      have h := he.2 i
      rw [residual] at h
      linarith only [h,neg_le_abs (p.sum i - q.sum i)]
    · change expense q i - q.sum i ≤ expense p i - p.sum i
      have h := he.2 i
      rw [residual] at h
      linarith only [h,le_abs_self (p.sum i - q.sum i)]
  intro h
  refine ⟨row_test (fun a => ?_),?_,fun i => ?_⟩
  · rw [evaluate_sub]
    exact sub_nonneg.mpr (h (.inl a))
  · rw [List.sum_append,List.sum_singleton]
    abel
  rw [residual,← le_sub_iff_add_le',abs_le]
  have h₁ : expense q i + q.sum i ≤ expense p i + p.sum i := h (.inr (.inl i))
  have h₂ : expense q i - q.sum i ≤ expense p i - p.sum i := h (.inr (.inr i))
  constructor <;> linarith

end Retain
end VASS.Ordinary.Raw.Terminal
