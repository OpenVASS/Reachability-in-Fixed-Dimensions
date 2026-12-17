import Proofs.Upper.EditDual.Value

/-! Stock allowances can be summed on either side of each position. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}
    {c : ℝ} {L M : ℕ}
    {F B C : ℕ → I → ℝ} {Z : J → ℝ}
    {A : Row I J h → ℝ} {W : Peak I h → ℝ}

def freePrice (A : Row I J h → ℝ) (t : ℕ) (i : I) : ℝ :=
  A (.inl (i,⟨min t h,Nat.lt_succ_of_le (min_le_right _ _)⟩))

def before (W : Peak I h → ℝ) (t : ℕ) (i : I) : ℝ :=
  if ht : t < h then W (.inl (i,⟨t,ht⟩)) else 0

def after (W : Peak I h → ℝ) (t : ℕ) (i : I) : ℝ :=
  if ht : t < h then W (.inr (i,⟨t,ht⟩)) else 0

theorem coord_id (A : Row I J h → ℝ) :
    coord h (freePrice A) (fun j => A (.inr j)) = A := by
  funext r
  rcases r with ⟨i,t⟩|j
  · simp [coord,freePrice,min_eq_left (Nat.le_of_lt_succ t.isLt)]
  rfl

theorem allowance_id (W : Peak I h → ℝ) :
    allowance h (before W) (after W) = W := by
  funext r
  rcases r with ⟨i,t⟩|⟨i,t⟩ <;> simp [allowance,before,after,t.isLt]

noncomputable def running (B C : ℕ → I → ℝ) (t : ℕ) (i : I) :=
  ∑ r ∈ range t, (B r i + C r i)

theorem running_succ (B C : ℕ → I → ℝ) (t : ℕ) (i : I) :
    running B C (t+1) i = running B C t i + (B t i + C t i) :=
  sum_range_succ ..

theorem sum_allowance [Fintype I] (B C : ℕ → I → ℝ) (h : ℕ) :
    (∑ j, allowance h B C j) = ∑ i, running B C h i := by
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,allowance,← sum_add_distrib]
  exact sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun t => B t i + C t i) _

structure Bounds (F B C : ℕ → I → ℝ) (Z : J → ℝ) (h K : ℕ) : Prop where
  cut : ∀ t i, |F t i| ≤ K
  extra : ∀ j, |Z j| ≤ K
  left : 0 ≤ B
  right : 0 ≤ C
  full : ∀ i, running B C h i ≤ K
  last : ∀ t, h ≤ t → ∀ i, F (t+1) i = F t i ∧ B t i = 0 ∧ C t i = 0

theorem bounds [Fintype I] (ha : ∀ i, |A i| ≤ K) (hw : 0 ≤ W) (hk : (∑ i, W i) ≤ K) :
    Bounds (freePrice A) (before W) (after W) (fun j => A (.inr j)) h K := by
  have hb : 0 ≤ before W := by
    intro t i
    unfold before
    split
    · exact hw _
    · exact le_rfl
  have hc : 0 ≤ after W := by
    intro t i
    unfold after
    split
    · exact hw _
    · exact le_rfl
  refine ⟨fun _ _ => ha _,fun _ => ha _,hb,hc,?_,?_⟩
  · intro i
    rw [← allowance_id W,sum_allowance] at hk
    exact (single_le_sum (f := running (before W) (after W) h) (fun j _ =>
      sum_nonneg (fun t _ => add_nonneg (hb t j) (hc t j))) (mem_univ i)).trans hk
  intro t ht i
  simp [freePrice,before,after,ht.not_gt,min_eq_right ht,min_eq_right (show h ≤ t+1 by omega)]

namespace Bounds

theorem stop (hb : Bounds F B C Z h K) (ht : h ≤ t) (i : I) :
    running B C t i = running B C h i := by
  induction t,ht using Nat.le_induction with
  | base => rfl
  | succ t h₁ ih =>
    obtain ⟨_,h₂,h₃⟩ := hb.last t h₁ i
    rw [running_succ,h₂,h₃,ih,add_zero,add_zero]

theorem cumulative (hb : Bounds F B C Z h K) (t : ℕ) (i : I) :
    0 ≤ running B C t i ∧ running B C t i ≤ K := by
  have hn : ∀ r, 0 ≤ B r i + C r i := fun r => add_nonneg (hb.left r i) (hb.right r i)
  refine ⟨sum_nonneg (fun r _ => hn r),?_⟩
  rcases le_total t h with ht|ht
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono ht) (fun r _ _ => hn r)).trans (hb.full i)
  rw [hb.stop ht]
  exact hb.full i

end Bounds

end VASS.Linear.Edit
