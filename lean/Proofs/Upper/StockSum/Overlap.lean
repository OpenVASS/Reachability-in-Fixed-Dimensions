import Statements.StockSum
import Proofs.Upper.WindowStock.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}
    {φ : ℕ → ℝ} {k₀ : ℕ} {g₀ : ℕ → Prop}
    {Λ : Cuts} {l u₁ l₁ j₁ j₂ : ℕ} {ok : Span → Prop}
    {α β ω : ℝ} {u₂ n₀ j₀ j₃ : ℕ} {χ ψ : ℕ → ℝ}

theorem overlaps (h : ∀ j < n, 0 ≤ χ j) (N : ℕ) :
    (∑ j ∈ range n, ∑ i ∈ Ico (j-N) (j+1), χ i) ≤
      ((N:ℝ)+1) * ∑ i ∈ range n, χ i := by
  have he (j) (hj : j ∈ range n) :
      (∑ i ∈ Ico (j-N) (j+1), χ i) =
        ∑ i ∈ range n, if i ≤ j ∧ j < i+N+1 then χ i else 0 := by
    rw [← sum_filter]
    have h' := mem_range.mp hj
    congr 1
    ext i
    simp only [mem_Ico,mem_filter,mem_range]
    omega
  rw [sum_congr rfl he,sum_comm,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hs : ((range n).filter fun j => i ≤ j ∧ j < i+N+1) ⊆ Ico i (i+N+1) :=
    fun _ hj => mem_Ico.mpr (mem_filter.mp hj).2
  apply mul_le_mul_of_nonneg_right _ (h i (mem_range.mp hi))
  have hc := card_le_card hs
  rw [Nat.card_Ico] at hc
  have : ((range n).filter fun j => i ≤ j ∧ j < i+N+1).card ≤ N+1 := by omega
  exact_mod_cast this

theorem sum_windows (hf : 0 ≤ f) (h : ∀ j < n, 0 ≤ χ j)
    (h₁ : ∀ j < n, ψ j ≤ f)
    (h₂ : ∀ j < n, N ≤ j → ψ j ≤ ∑ i ∈ Ico (j-N) (j+1), χ i) :
    (∑ j ∈ range n, ψ j) ≤ (N:ℝ)*f + ((N:ℝ)+1)*(∑ j ∈ range n, χ j) := by
  have hg (j) (hj : j ∈ range n) : ψ j ≤
      (if j < N then f else 0) + ∑ i ∈ Ico (j-N) (j+1), χ i := by
    have he := mem_range.mp hj
    split
    · exact (h₁ j he).trans (le_add_of_nonneg_right (sum_nonneg fun _ hi =>
        h _ ((Nat.le_of_lt_succ (mem_Ico.mp hi).2).trans_lt he)))
    next h' => simpa using h₂ j he (le_of_not_gt h')
  have he := sum_le_sum hg
  rw [sum_add_distrib] at he
  refine he.trans (add_le_add ?_ (overlaps h N))
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hs : ((range n).filter fun j => j < N) ⊆ range N :=
    fun _ hj => mem_range.mpr (mem_filter.mp hj).2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hs).trans_eq
    (card_range N))) hf

theorem Limits.length (h : Limits A m C) :
    ∃ p : ℕ, C^20 ≤ (p:ℝ) ∧ ((p+p+2:ℕ):ℝ)+1 ≤ C^21 := by
  have hc := h.pos
  refine ⟨⌈C^20⌉₊,Nat.le_ceil _,?_⟩
  push_cast
  have ht := one_le_pow₀ (n:=20) h.one
  linarith only [ht,Nat.ceil_lt_add_one (show 0 ≤ C^20 by positivity),
    mul_le_mul_of_nonneg_right h.base (show 0 ≤ C^20 by positivity)]

end VASS.Ordinary.Travel.Pricing
