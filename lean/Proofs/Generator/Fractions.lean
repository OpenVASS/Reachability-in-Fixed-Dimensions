import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
Continued fractions, §§3–4. A list is in order from the lowest *paired*
digit up to and including the control digit. The single counter h is
separate. Working from the top down gives a useful subtraction-free
recursion for the full marked and unmarked trees.
-/

namespace VASS.Gen

abbrev Digits := List ℕ

/-- Pair of full counts, first with one compulsory child (marked), then
with two. At the empty list the second count is the final-node count.
The auxiliary first count includes the visit to its parent at level L. -/
def counts (a b : ℚ) : Digits → ℚ × ℚ
  | [] => (a,b)
  | x :: l =>
    let v := counts a b l
    (v.1 + x * v.2, v.1 + (x+1) * v.2)

def qm (l : Digits) := (counts 1 0 l).1
def q (l : Digits) := (counts 1 0 l).2
def pm (l : Digits) := (counts 1 1 l).1
def p (l : Digits) := (counts 1 1 l).2

@[simp] theorem qm_nil : qm [] = 1 := rfl
@[simp] theorem pm_nil : pm [] = 1 := rfl
@[simp] theorem q_nil : q [] = 0 := rfl
@[simp] theorem p_nil : p [] = 1 := rfl

theorem qm_cons (x : ℕ) (l : Digits) : qm (x::l) = qm l + x*q l := rfl
theorem pm_cons (x : ℕ) (l : Digits) : pm (x::l) = pm l + x*p l := rfl
theorem q_cons (x : ℕ) (l : Digits) : q (x::l) = qm l + (x+1)*q l := rfl
theorem p_cons (x : ℕ) (l : Digits) : p (x::l) = pm l + (x+1)*p l := rfl

theorem q_step (x : ℕ) (l : Digits) : q (x::l) = qm (x::l) + q l := by
  rw [q_cons,qm_cons]; ring

theorem p_step (x : ℕ) (l : Digits) : p (x::l) = pm (x::l) + p l := by
  rw [p_cons,pm_cons]; ring

theorem det (l : Digits) : qm l*p l - pm l*q l = 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [qm_cons,p_cons,pm_cons,q_cons]
    linear_combination ih

theorem data_le (l : Digits) :
    1 ≤ qm l ∧ 0 ≤ q l ∧ qm l ≤ pm l ∧ q l ≤ p l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hm,hq,hpm,hp⟩ := ih
    rw [qm_cons,q_cons,pm_cons,p_cons]
    have hn : (0 : ℚ) ≤ x := by positivity
    refine ⟨hm.trans (le_add_of_nonneg_right (by positivity)),?_,?_,?_⟩
    · linarith [mul_nonneg (by positivity : 0 ≤ (x : ℚ) + 1) hq]
    · gcongr
    · gcongr

theorem qm_pos (l : Digits) : 0 < qm l := lt_of_lt_of_le zero_lt_one (data_le l).1
theorem q_nn (l : Digits) : 0 ≤ q l := (data_le l).2.1
theorem pm_pos (l : Digits) : 0 < pm l := (qm_pos l).trans_le (data_le l).2.2.1
theorem p_nn (l : Digits) : 0 ≤ p l := (q_nn l).trans (data_le l).2.2.2

theorem q_grow (x : ℕ) (l : Digits) : q l < q (x::l) := by
  rw [q_step]
  exact lt_add_of_pos_left _ (qm_pos _)

theorem q_pos {l : Digits} (hl : l ≠ []) : 0 < q l := by
  cases l with
  | nil => contradiction
  | cons x l => exact (q_nn l).trans_lt (q_grow x l)

theorem q_cons_pos (x : ℕ) (l : Digits) : 0 < q (x::l) := q_pos (List.cons_ne_nil _ _)

/-- The suffix response is small even for a run of zero digits. -/
theorem q_bound (l : Digits) : q l ≤ (l.length : ℚ) * qm l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [q_step,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    have hm : qm l ≤ qm (x::l) := by
      rw [qm_cons]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (q_nn _))
    exact add_le_add_left (ih.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))) _

def low (l : Digits) := pm l / qm l
def rate (l : Digits) := p l / q l
def gap (l : Digits) := 1 / (q l * qm l)
def upper (x : ℕ) (l : Digits) := rate ((x+1)::l)
def plusGap (x : ℕ) (l : Digits) := 1 / (q (x::l) * q ((x+1)::l))

theorem low_ge (l : Digits) : 1 ≤ low l :=
  (one_le_div (qm_pos _)).mpr (data_le l).2.2.1

theorem gap_pos {l : Digits} (h : l ≠ []) : 0 < gap l :=
  one_div_pos.mpr (mul_pos (q_pos h) (qm_pos _))

theorem plus_pos (x : ℕ) (l : Digits) : 0 < plusGap x l :=
  one_div_pos.mpr (mul_pos (q_cons_pos ..) (q_cons_pos ..))

theorem rate_eq {l : Digits} (h : l ≠ []) : rate l = low l + gap l := by
  have ha := q_pos h
  have hb := qm_pos l
  unfold rate low gap
  field_simp
  linarith [det l]

theorem low_rate {l : Digits} (h : l ≠ []) : low l ≤ rate l := by
  rw [rate_eq h]
  exact le_add_of_nonneg_right (gap_pos h).le

theorem low_next (x : ℕ) (l : Digits) : low ((x+1)::l) = rate (x::l) := by
  simp only [low,rate,qm_cons,pm_cons,q_cons,p_cons,Nat.cast_succ]

theorem qm_next (x : ℕ) (l : Digits) : qm ((x+1)::l) = q (x::l) := by
  simp only [qm_cons,q_cons,Nat.cast_succ]

theorem q_next (x : ℕ) (l : Digits) : q ((x+1)::l) = q (x::l) + q l := by
  rw [q_step,qm_next]

theorem plus_eq (x : ℕ) (l : Digits) : gap ((x+1)::l) = plusGap x l := by
  unfold gap plusGap
  rw [qm_next,mul_comm]

theorem upper_eq (x : ℕ) (l : Digits) :
    upper x l = rate (x::l) + plusGap x l := by
  rw [upper,rate_eq (List.cons_ne_nil _ _),low_next,plus_eq]

theorem plus_le_gap (x : ℕ) (l : Digits) : plusGap x l ≤ gap (x::l) := by
  unfold plusGap gap
  have hl := q_cons_pos x l
  have hm := qm_pos (x::l)
  apply one_div_le_one_div_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ hl.le
  rw [q_next,q_step x]
  linarith [q_nn l]

theorem plus_bound (x : ℕ) (l : Digits) :
    gap (x::l) ≤ (1 + 2*l.length) * plusGap x l := by
  have ha := q_cons_pos x l
  have hb := qm_pos (x::l)
  have hc := q_cons_pos (x+1) l
  have hg : q l ≤ l.length * qm (x::l) := by
    refine (q_bound l).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [qm_cons]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (q_nn _))
  unfold gap plusGap
  field_simp
  rw [q_next,q_step x]
  linarith

theorem det_tail (x : ℕ) (l : Digits) :
    q (x::l) * p l - p (x::l) * q l = 1 := by
  rw [q_cons,p_cons]
  linear_combination det l

theorem low_cons_ge (x : ℕ) (l : Digits) : low l ≤ low (x::l) := by
  apply (div_le_div_iff₀ (qm_pos l) (qm_pos (x::l))).mpr
  rw [pm_cons,qm_cons]
  have h := det l
  have h' := mul_nonneg (Nat.cast_nonneg x : (0:ℚ) ≤ x) (show 0 ≤ qm l*p l - pm l*q l by linarith)
  linarith

theorem rate_cons_le (x : ℕ) {l : Digits} (hl : l ≠ []) : rate (x::l) ≤ rate l := by
  apply (div_le_div_iff₀ (q_cons_pos ..) (q_pos hl)).mpr
  linarith [det_tail x l]

end VASS.Gen
