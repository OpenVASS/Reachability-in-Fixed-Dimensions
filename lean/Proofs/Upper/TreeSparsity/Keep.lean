import Statements.TreeSparsity
import Proofs.Upper.Conic.Theorem
import Mathlib.Tactic.Linarith

namespace VASS.Linear.Tree

open Finset

variable {p h n : ℕ} {K O : Type} {c : K → Finset O} {P R : Finset O}
  {s t : Finset K} {label : K → ℕ} {L : Finset ℕ}
  {v : K → O → ℝ} {w x y : K → ℝ} {r : ℝ} {i : O}

theorem keep (s : Finset K) (P : Finset O) (v : K → O → ℝ) (w : K → ℝ)
    (hx : ∀ a ∈ s, 0 ≤ x a) :
    ∃ (t : Finset K) (y : K → ℝ), t ⊆ s ∧ t.card ≤ P.card+1 ∧
      (∀ a ∈ t, 0 ≤ y a) ∧ (∀ i ∈ P, balance v t y i = balance v s x i) ∧
      (∑ a ∈ t, y a * w a) = ∑ a ∈ s, x a * w a := by
  classical
  let f (a : K) : (↥P → ℝ) × ℝ := (fun i => v a i,w a)
  obtain ⟨t,y,ht,hc,hy,he⟩ := Conic.sparse s f x hx
  refine ⟨t,y,ht,?_,hy,?_,?_⟩
  · simpa [Module.finrank_prod,Module.finrank_pi] using hc
  · intro i hi
    have e := congrArg Prod.fst he
    rw [Prod.fst_sum,Prod.fst_sum] at e
    simpa [balance,f,sum_apply] using congrFun e ⟨i,hi⟩
  · have e := congrArg Prod.snd he
    rw [Prod.snd_sum,Prod.snd_sum] at e
    simpa [f] using e

theorem part_sub (s : Finset K) (label : K → ℕ) (j : ℕ) :
    part s label j ⊆ s := filter_subset ..

theorem label_eq {a : K} (h : a ∈ part s label n) : label a = n := (mem_filter.mp h).2

theorem sum_parts (hc : ∀ a ∈ s, label a ∈ L) (f : K → ℝ) :
    (∑ j ∈ L, ∑ a ∈ part s label j, f a) = ∑ a ∈ s, f a :=
  sum_fiberwise_of_maps_to hc _

theorem sum_balances (hc : ∀ a ∈ s, label a ∈ L) (v : K → O → ℝ) (x : K → ℝ) (i : O) :
    (∑ j ∈ L, balance v (part s label j) x i) = balance v s x i :=
  sum_parts hc _

theorem zero_column (hi : ∀ a ∈ s, i ∉ c a)
    (hv : ∀ a ∈ s, ∀ j ∉ c a, v a j = 0) (x : K → ℝ) : balance v s x i = 0 :=
  sum_eq_zero fun a ha => by rw [hv a ha _ (hi a ha),mul_zero]

end VASS.Linear.Tree
