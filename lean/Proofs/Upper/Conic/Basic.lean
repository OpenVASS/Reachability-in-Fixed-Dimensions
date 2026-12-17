import Statements.Conic

namespace VASS.Linear.Conic

open Finset
variable {I J E : Type} [AddCommGroup E] [Module ℝ E]
  {P Q : E → Prop} {x y : E} {s t : Finset I} {a b : I → ℝ} {v : I → E}

theorem zero (P : E → Prop) : Conic P 0 :=
  ⟨Empty,inferInstance,isEmptyElim,0,isEmptyElim,isEmptyElim,by simp⟩

theorem single (h : P x) : Conic P x :=
  ⟨Unit,inferInstance,fun _ => x,fun _ => 1,fun _ => h,fun _ => zero_le_one,by simp⟩

theorem add (hx : Conic P x) (hy : Conic P y) : Conic P (x+y) := by
  obtain ⟨I,fi,v,a,hv,ha,rfl⟩ := hx
  obtain ⟨J,fj,w,b,hw,hb,rfl⟩ := hy
  refine ⟨I ⊕ J,inferInstance,Sum.elim v w,Sum.elim a b,?_,?_,?_⟩
  · exact Sum.rec hv hw
  · exact Sum.rec ha hb
  · simp [Fintype.sum_sum_type]

theorem scale (hx : Conic P x) {r : ℝ} (hr : 0 ≤ r) : Conic P (r • x) := by
  obtain ⟨I,fi,v,a,hv,ha,rfl⟩ := hx
  exact ⟨I,fi,v,fun i => r*a i,hv,fun i => mul_nonneg hr (ha i),
    by simp only [mul_smul,smul_sum]⟩

theorem sum (s : Finset I) (hv : ∀ i ∈ s, Conic P (v i)) : Conic P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero P
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hv i (mem_insert_self ..)).add (ih fun j hj => hv j (mem_insert_of_mem hj))

theorem trans (hx : Conic P x) (h : ∀ v, P v → Conic Q v) : Conic Q x := by
  obtain ⟨I,fi,v,a,hv,ha,rfl⟩ := hx
  exact sum univ fun i _ => (h _ (hv i)).scale (ha i)

theorem mono (hx : Conic P x) (h : ∀ v, P v → Q v) : Conic Q x :=
  hx.trans fun _ hy => single (h _ hy)

end VASS.Linear.Conic
