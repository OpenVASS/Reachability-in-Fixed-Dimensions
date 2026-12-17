import Proofs.Upper.TreeSparsity.Score

namespace VASS.Linear.Tree

open Finset

variable {p h n : ℕ} {K O : Type} {c : K → Finset O} {P R : Finset O}
  {s t : Finset K} {label : K → ℕ} {L : Finset ℕ}
  {v : K → O → ℝ} {w x y : K → ℝ} {r : ℝ} {i : O}

variable {q : ℕ → Finset K} {b : ℕ → ℝ} {u : ℕ → K → ℝ}

theorem joined_part [DecidableEq K] (h : ∀ j ∈ L, q j ⊆ part s label j)
    {j : ℕ} (hj : j ∈ L) : part (L.biUnion q) label j = q j := by
  ext a
  rw [part,mem_filter]
  constructor
  · rintro ⟨ha,hl⟩
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp ha
    have eq : i = j := (label_eq (h i hi he)).symm.trans hl
    exact eq ▸ he
  · intro ha
    exact ⟨mem_biUnion.mpr ⟨j,hj,ha⟩,label_eq (h j hj ha)⟩

def merge (label : K → ℕ) (b : ℕ → ℝ) (u : ℕ → K → ℝ) (a : K) :=
  b (label a) * u (label a) a

theorem merge_sum {j : ℕ} (ht : ∀ a ∈ t, label a = j) (b : ℕ → ℝ)
    (u : ℕ → K → ℝ) (f : K → ℝ) :
    (∑ a ∈ t, merge label b u a * f a) = b j * ∑ a ∈ t, u j a * f a := by
  rw [mul_sum]
  exact sum_congr rfl fun a ha => by rw [merge,ht a ha,mul_assoc]

theorem merge_balance {j : ℕ} (ht : ∀ a ∈ t, label a = j) (b : ℕ → ℝ)
    (u : ℕ → K → ℝ) (v : K → O → ℝ) (i : O) :
    balance v t (merge label b u) i = b j * balance v t (u j) i :=
  merge_sum ht b u (fun a => v a i)

variable [Fintype O] [DecidableEq O]

theorem merge_score {j : ℕ} (ht : ∀ a ∈ t, label a = j)
    (hb : 0 ≤ b j) (u : ℕ → K → ℝ) (v : K → O → ℝ) (w : K → ℝ) (r : ℝ) (R : Finset O) :
    score v w r R t (merge label b u) = b j * score v w r R t (u j) := by
  simp only [score,merge_sum ht,merge_balance ht,abs_mul,abs_of_nonneg hb,← mul_sum]
  ring

theorem join (h : Separate c s R label) (hv : ∀ a ∈ s, ∀ i ∉ c a, v a i = 0)
    (w : K → ℝ) (r : ℝ) (ht : ∀ j ∈ L, q j ⊆ part s label j)
    (hs : ∀ j ∈ L, (q j).card ≤ n) (hb : ∀ j ∈ L, 0 ≤ b j)
    (hu : ∀ j ∈ L, ∀ a ∈ q j, 0 ≤ u j a) :
    ∃ (t : Finset K) (y : K → ℝ), t ⊆ s ∧ t.card ≤ L.card*n ∧
      (∀ a ∈ t, 0 ≤ y a) ∧
      (∀ i, balance v t y i = ∑ j ∈ L, b j * balance v (q j) (u j) i) ∧
      score v w r R t y = ∑ j ∈ L, b j * score v w r R (q j) (u j) := by
  classical
  have ht' (j) (hj : j ∈ L) (a) (ha : a ∈ q j) : label a = j :=
    label_eq (ht j hj ha)
  have sub : L.biUnion q ⊆ s := by
    intro a ha
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp ha
    exact part_sub _ _ _ (ht j hj he)
  have cover (a) (ha : a ∈ L.biUnion q) : label a ∈ L := by
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp ha
    rwa [ht' j hj _ he]
  refine ⟨_,merge label b u,sub,?_,?_,?_,?_⟩
  · exact card_biUnion_le.trans ((sum_le_sum hs).trans (by simp))
  · intro a ha
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp ha
    rw [merge,ht' j hj _ he]
    exact mul_nonneg (hb j hj) (hu j hj a he)
  · intro i
    rw [← sum_balances cover]
    exact sum_congr rfl fun j hj => by rw [joined_part ht hj,merge_balance (ht' j hj)]
  · rw [← (h.mono sub).split cover (fun a ha => hv a (sub ha))]
    exact sum_congr rfl fun j hj => by rw [joined_part ht hj,merge_score (ht' j hj) (hb j hj)]

end VASS.Linear.Tree
