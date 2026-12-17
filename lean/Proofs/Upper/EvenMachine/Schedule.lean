import Proofs.Upper.EvenMachine.Correct
import Proofs.Upper.EvenMachine.Interpreter
import Proofs.Transducer.Reduction

/-! Closure under the implementation costs. The index varies
with the input. All overhead is paid for by increasing a single
elementary padding parameter. -/

namespace VASS.Ordinary.EvenMachine

open Bounds Numerical Printer

variable {X : Type} {B : Family X} {s f : X → ℕ} {p : ℕ → Prop}

theorem two_within (h : Within B s) : Within B (fun x => F 2 (s x)) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i+1,fun x => (F_mono _ (hi x)).trans (B.grow i x)⟩

theorem elementary_within (h : Within B s) (a : ℕ) :
    Within B (fun x => elementary a (s x)) := by
  have H (n : ℕ) : Within B (fun x => (F 2)^[n] (s x+a)) := by
    induction n with
    | zero => exact h.add (.const a)
    | succ n ih =>
      rw [Function.iterate_succ']
      exact two_within ih
  exact H a

theorem within_elem (h : Within B s) (hf : Elem s f) : Within B f := by
  obtain ⟨a,ha⟩ := hf
  exact (elementary_within h a).lower ha

theorem loop_within {k y : X → ℕ} (hk : Within B k) (hy : Within B y) (a : ℕ) :
    Within B (fun x => loopTime a (k x) (y x)) := by
  have hm := (hk.add (.const 2)).pow ((hk.add (.const 1)).mul (hy.add (.const 1)))
  have hb := elementary_within (((hm.add hy).add (hk.add (.const 2))).add (.const 1)) a
  exact (((hk.add (.const 1)).mul hy).mul ((Within.const 1).add hb)).add (.const 1)

noncomputable def schedule (hp : Selects p) : Family Word :=
  ⟨fun c w => cutoff (clockIndex p w) c w.length,
    fun c w => cutoff_step (clock_range hp w).1 c w.length⟩

noncomputable def limit (p : ℕ → Prop) (c : ℕ) (w : Word) := cutoff (clockIndex p w) c w.length

theorem length_within (hp : Selects p) : Within (schedule hp) List.length :=
  ⟨0,fun w => cutoff_ge _ 0 w.length⟩

theorem index_within (hp : Selects p) : Within (schedule hp) (clockIndex p) :=
  ((length_within hp).add (.const 3)).lower fun w => (clock_range hp w).2

theorem limit_within (hp : Selects p) (c : ℕ) : Within (schedule hp) (limit p c) :=
  ⟨c,fun _ => le_rfl⟩

theorem quadratic_within (hp : Selects p) (c C : ℕ) :
    ∃ a, ∀ w : Word, C*(w.length + limit p c w + 2)^2 ≤ limit p a w :=
  (Within.const C).mul ((((length_within hp).add (limit_within hp c)).add (.const 2)).pow
    (.const 2))

end VASS.Ordinary.EvenMachine
