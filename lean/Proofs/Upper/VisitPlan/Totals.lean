import Proofs.Upper.VisitPlan.Steps
import Proofs.Upper.ActualLedger.List

namespace VASS.Ordinary.Raw.Terminal

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {N U : Type} [Fintype N] [Fintype U] {S : Positions d n P}
    {l : Fin n} {j : Fee d P} {h : ℕ}
    {f : Fin n → Stock d} {g : N → List (Arc d)} {μ : N → ℝ}
    {e : N → Timeline.Step n T (Fee d P)} {o : Timeline.Step n T (Fee d P)}

theorem mass_subtype (T : Finset (Fin d)) (x : Stock d) :
    mass T x = ∑ i : T, x i := by
  unfold mass
  rw [← Finset.sum_finset_coe]
  rfl

theorem spent_eq_sum (I : Letter d P) (f : Fin n → Stock d) :
    spent I (List.ofFn f) = ∑ t, spent I [f t] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    exact (spent_append I [f 0] _).trans (congrArg (spent I [f 0] + ·) (ih _))

theorem Represents.at_cut (hr : Represents I T e μ f) (x y : Stock d)
    (S : Positions d n P) (h : ℕ) (i : T) :
    (x+((List.ofFn f).take h).sum) i = (S.job T x y).stock e μ h i := by
  rw [Outer.prefix_sum,Pi.add_apply]
  unfold beforeSum Job.stock
  congr 1
  rw [Finset.sum_apply]
  have e₀ (t : Fin n) : (if t.val < h then f t i else 0) =
      ∑ k, if t.val < h then (if (e k).time = t then μ k * (e k).change i else 0) else 0 := by
    by_cases ht : t.val < h <;> simp [ht,hr.change]
  simp only [ite_apply,Pi.zero_apply,e₀]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (e k).time]
  · simp
  · intro t _ ht
    simp [Ne.symm ht]
  simp

theorem Represents.exit (hr : Represents I T e μ f) (x y : Stock d)
    (S : Positions d n P) (i : T) :
    (x+(List.ofFn f).sum) i = (S.job T x y).stock e μ n i := by
  simpa only [List.take_of_length_le (show (List.ofFn f).length ≤ n by simp)] using
    hr.at_cut x y S n i

theorem Represents.at_mass (hr : Represents I T e μ f) (x y : Stock d)
    (S : Positions d n P) (h : ℕ) :
    mass T (x+((List.ofFn f).take h).sum) = size ((S.job T x y).stock e μ h) := by
  rw [mass_subtype]
  exact Finset.sum_congr rfl fun i _ => hr.at_cut x y S h i

theorem Represents.usage_eq (hr : Represents I T e μ f) :
    spent I (List.ofFn f) = usage e μ := by
  ext j
  rw [spent_eq_sum,Finset.sum_apply]
  simp only [hr.charge]
  rw [Finset.sum_comm]
  simp [usage]

theorem Represents.travel_eq (hr : Represents I T e μ f) :
    travel T (List.ofFn f) = motion e μ n := by
  rw [travel,mass_subtype,expense,List.map_ofFn,List.sum_ofFn]
  simp only [Finset.sum_apply,Function.comp_apply,Linear.Selection.variation,hr.variation]
  simp only [Finset.sum_comm (s := Finset.univ (α := Fin n)) (t := Finset.univ (α := N))]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Finset.sum_comm]
  simp [motion,Finset.mul_sum]

end Retain
end VASS.Ordinary.Raw.Terminal
