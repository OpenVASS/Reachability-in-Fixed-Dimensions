import Statements.DatedPrices
import Proofs.Upper.AccountSeams.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Finset Matrix Span Shorten
open scoped Classical

variable {d h t a n E M L p k j R : ℕ} {I J K : Type} {A : Data} {b m : ℝ}
    {T : K → Term d I J} {F W : Account I} {date : K → ℕ} {x : K → ℝ}
    {y : I → ℝ} {U V P : Finset I} {i : I} {u : K}

namespace Dated

def quiet (u : Term d I J) : Term d I J := {u with price := 0, offset := 0}

def here (date : K → ℕ) (x : K → ℝ) (t : ℕ) (a : K) := date a = t ∧ x a ≠ 0

noncomputable def track [DecidableEq I] (W : Account I) (date : K → ℕ)
    (T : K → Term d I J) (x : K → ℝ) : Track d I J K I := fun t =>
  { term a := if here date x t a then T a else quiet (T a)
    frame _ := Frame.full I
    copy a := if here date x t a then (Frame.full I).gen else 0
    weight a := if date a = t then x a else 0
    price := W.rate t
    input := W.input t
    output := W.output t }

variable [Fintype I] [DecidableEq I]

theorem one_eval (i : I) (p : I → ℝ) :
    evaluate ((Frame.full I).gen i) p = p i := by
  simp [Frame.full,evaluate,Pi.single_apply,ite_mul,eq_comm]

theorem one_apply (v : I → ℤ) : applyInt (Frame.full I).gen v = v := by
  ext i
  simp [Frame.full,applyInt,dot,Pi.single_apply,ite_mul,eq_comm]

omit [DecidableEq I] in
theorem quiet_ready (u : Term d I J) (hr : u.query.Ready A.entry)
    (hl : Limited u.query.graph u.map A.entry) (hb : 0 ≤ b) :
    (quiet u).Ready A.entry A.power b := by
  refine ⟨hr,hl,?_⟩
  intro r _ _ w _
  simp only [reserve,value,quiet,zero_dotProduct,mul_zero,zero_add]
  exact mul_nonneg hb (Nat.cast_nonneg _)

theorem valid (hf : Dated F h date T x A b) (hw : W.Joined F h) (ht : t < h) :
    (track W date T x t).Valid A b := by
  refine ⟨hf.width.le,hf.width.le,?_,hw.left t ht,hw.right t ht,?_,
    fun _ => Frame.full_valid hf.full,?_,?_,?_,?_⟩
  · intro a
    change 0 ≤ if date a = t then x a else 0
    split
    · exact hf.nonneg a
    exact le_rfl
  · intro a
    simp only [track]
    split
    · exact (Frame.full_valid le_rfl).generators
    simp [Fits]
  · intro a i
    simp only [track]
    split
    next ha =>
      rw [one_apply,hf.prices a ha.2,ha.1,hw.same]
    simp [quiet,applyInt,evaluate,dot]
  · intro a
    simp only [track]
    split
    next ha => exact hf.test a ha.2
    exact quiet_ready _ (hf.ready a) (hf.limited a) hf.floor
  · intro a
    simp only [track]
    split <;> exact hf.guards a
  · intro a
    simp only [track]
    split <;> exact hf.small a

end Dated

end VASS.Ordinary.Travel.Pricing
