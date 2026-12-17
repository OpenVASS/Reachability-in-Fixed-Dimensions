import Proofs.Upper.EditGrid.Mesh
import Mathlib.Tactic.FieldSimp

/-! Bounds on original and rounded edit prices. -/

namespace VASS.Linear.Edit

open Finset Matrix
open scoped Classical

variable {I J U : Type} {i : I} {j : J} {u : U} {h t r n l w K D a b : ℕ}
    {T : ℕ → Finset I} {x y : ℝ} {s g z : Finset ℕ} {m : U → ℝ}
    {v : U → Item I J} {e : Item I J} {p q : Rates I J}

variable [Fintype I] [Fintype J]

theorem dot_bound {c f : I → ℝ} {R : ℝ} (h : ∀ i, |c i| ≤ R) :
    |c ⬝ᵥ f| ≤ R * ∑ i, |f i| := by
  rw [dotProduct,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

theorem reward_abs {A B F : I → ℝ} {Z : J → ℝ} {R : ℝ}
    (he : e.Limited D) (hr : 0 ≤ R)
    (ha : ∀ i, |A i| ≤ R) (hb : ∀ i, |B i| ≤ R)
    (hf : ∀ i, |F i| ≤ R) (hz : ∀ j, |Z j| ≤ R) :
    |reward A B F Z e| ≤ 2*R*(D*e.length) := by
  have hu : |(A-F) ⬝ᵥ e.input| ≤ 2*R*(∑ i, e.input i) := by
    have h : ∀ i, |(A-F) i| ≤ 2*R := by
      intro i
      rw [Pi.sub_apply,two_mul]
      exact (abs_sub _ _).trans (add_le_add (ha i) (hf i))
    simpa only [abs_of_nonneg (he.left _)] using dot_bound (f := e.input) h
  have hv : |(B-F) ⬝ᵥ e.output| ≤ 2*R*(∑ i, e.output i) := by
    have h : ∀ i, |(B-F) i| ≤ 2*R := by
      intro i
      rw [Pi.sub_apply,two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb i) (hf i))
    simpa only [abs_of_nonneg (he.right _)] using dot_bound (f := e.output) h
  have hw := dot_bound (f := e.obs) (R := 2*R) (fun j => (hz j).trans (by linarith))
  refine (abs_sub _ _).trans (le_trans (add_le_add ((abs_sub _ _).trans
    (add_le_add hu hv)) hw) ?_)
  rw [← mul_add,← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left he.bound (by positivity)

theorem Rates.Box.low (hp : p.Box T K) (he : e.Limited D) :
    -(4*K*D)*e.length ≤ p.value e := by
  have hu := reward_abs he (by positivity : 0 ≤ 2*(K:ℝ))
    (hp.cut e.time) (hp.cut (e.time+1)) (hp.offset e.time) hp.extra
  unfold value
  linarith only [(abs_le.mp hu).1]

noncomputable def round (K D : ℕ) (x : ℝ) := decode (code K D x)

noncomputable def Rates.round (p : Rates I J) (K D : ℕ) : Rates I J :=
  ⟨fun t i => Edit.round K D (p.cut t i), fun t i => Edit.round K D (p.offset t i),
    fun j => Edit.round K D (p.extra j)⟩

theorem Rates.Box.rounded (hp : p.Box T K) (hd : 1 ≤ D) (he : e.Limited D)
    (h : e.length ≤ p.value e) : 3*e.length/4 ≤ (p.round K D).value e := by
  let q := p.round K D
  have ha (t i) : |(p.cut t - q.cut t) i| ≤ 1/(16*(D:ℝ)) :=
    mesh hd (hp.cut t i)
  have hb (i) : |(p.offset e.time - q.offset e.time) i| ≤ 1/(16*(D:ℝ)) :=
    mesh hd (hp.offset e.time i)
  have hc (j) : |(p.extra - q.extra) j| ≤ 1/(16*(D:ℝ)) :=
    mesh hd (hp.extra j)
  have hu := reward_abs he (by positivity) (ha e.time) (ha (e.time+1)) hb hc
  have hd' : (D : ℝ) ≠ 0 := by positivity
  have hx : 2*(1/(16*(D:ℝ)))*(D*e.length) = e.length/8 := by
    field_simp
    ring
  have heq : reward (p.cut e.time - q.cut e.time) (p.cut (e.time+1) - q.cut (e.time+1))
      (p.offset e.time - q.offset e.time) (p.extra - q.extra) e =
      p.value e - q.value e := by
    simp only [value,reward,sub_dotProduct]
    ring
  rw [heq,hx] at hu
  change _ ≤ q.value e
  linarith only [(abs_le.mp hu).2,h,he.nonneg]

end VASS.Linear.Edit
