import Proofs.Upper.TreeSparsity.Keep

namespace VASS.Linear.Tree

open Finset

variable {p h n : ℕ} {K O : Type} {c : K → Finset O} {P R : Finset O}
  {s t : Finset K} {label : K → ℕ} {L : Finset ℕ}
  {v : K → O → ℝ} {w x y : K → ℝ} {r : ℝ} {i : O}

theorem Separate.mono (h : Separate c s R label) (ht : t ⊆ s) : Separate c t R label :=
  fun a ha b hb => h a (ht ha) b (ht hb)

theorem Separate.absolute (h : Separate c s R label) (hc : ∀ a ∈ s, label a ∈ L)
    (hv : ∀ a ∈ s, ∀ j ∉ c a, v a j = 0) (hi : i ∉ R) (x : K → ℝ) :
    (∑ j ∈ L, |balance v (part s label j) x i|) = |balance v s x i| := by
  by_cases he : ∃ a ∈ s, i ∈ c a
  · obtain ⟨a,ha,hi'⟩ := he
    have hz (j : ℕ) (_ : j ∈ L) (hj : j ≠ label a) :
        balance v (part s label j) x i = 0 := by
      apply zero_column _ (fun b hb => hv b ((part_sub ..) hb))
      intro b hb hbi
      exact hj ((label_eq hb).symm.trans (h b ((part_sub ..) hb) a ha i hbi hi' hi))
    rw [← sum_balances hc v x i,sum_eq_single_of_mem (label a) (hc a ha)
      (fun j h' hj => by rw [hz j h' hj,abs_zero]),sum_eq_single_of_mem _ (hc a ha) hz]
  · push Not at he
    rw [zero_column he hv,abs_zero]
    exact sum_eq_zero fun j _ => by
      rw [zero_column (c:=c) (fun a ha => he a ((part_sub ..) ha))
        (fun a ha => hv a ((part_sub ..) ha)),abs_zero]

variable [Fintype O] [DecidableEq O]

theorem Separate.split (h : Separate c s R label) (hc : ∀ a ∈ s, label a ∈ L)
    (hv : ∀ a ∈ s, ∀ j ∉ c a, v a j = 0) (w x : K → ℝ) (r : ℝ) :
    (∑ j ∈ L, score v w r R (part s label j) x) = score v w r R s x := by
  simp only [score,sum_sub_distrib,sum_parts hc,← mul_sum]
  rw [sum_comm (s:=L) (t:=univ \ R)]
  congr 2
  exact sum_congr rfl fun i hi => h.absolute hc hv (mem_sdiff.mp hi).2 x

theorem inside_score (hc : ∀ a ∈ s, c a ⊆ P)
    (hv : ∀ a ∈ s, ∀ j ∉ c a, v a j = 0) (w x : K → ℝ) (r : ℝ) :
    score v w r P s x = ∑ a ∈ s, x a * w a := by
  have hz : ∑ i ∈ univ \ P, |balance v s x i| = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [zero_column (fun a ha he => (mem_sdiff.mp hi).2 (hc a ha he)) hv,abs_zero]
  simp [score,hz]

theorem score_restrict (hp : P ⊆ R) (v : K → O → ℝ) (w x : K → ℝ) (r : ℝ) (s : Finset K) :
    score v w r P s x = score v w r R s x - r * ∑ i ∈ R \ P, |balance v s x i| := by
  have he : univ \ P = (univ \ R) ∪ (R \ P) := by
    ext i
    by_cases h : i ∈ R
    · simp [h]
    · simp [h,show i ∉ P from fun e => h (hp e)]
  have hd : Disjoint (univ \ R) (R \ P) :=
    disjoint_left.mpr fun _ h e => (mem_sdiff.mp h).2 (mem_sdiff.mp e).1
  rw [score,score,he,sum_union hd,mul_add,sub_sub]

end VASS.Linear.Tree
