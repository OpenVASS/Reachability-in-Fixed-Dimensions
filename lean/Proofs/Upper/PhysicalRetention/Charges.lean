import Statements.PhysicalRetention
import Proofs.Upper.VisitRetention.Theorem

/-! The two signed charges of a coordinate sum to twice its
variation. Their absolute values are among the fees in the price bound.
Both estimates apply on the full space, even for an empty test set. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Linear.Timeline Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L H M : ℕ} {G : List (Arc d)} {A : Chunk d}
  {T R J : Finset (Fin d)} {x y z : Stock d} {p q r : List (Stock d)}
  {I : Letter d P} {C : Visit d P} {cs ds : List (Visit d P)}
  {S : Positions d n P} {N : Type} [Fintype N]
  {e : N → Timeline.Step n T (Fee d P)} {μ : N → ℝ} {f : Fin n → Stock d}

theorem physical_charges (I : Letter d P) (p : List (Stock d)) :
    2 * travel Finset.univ p ≤ ∑ j, |spent I p j| := by
  simp only [Fintype.sum_sum_type,spent,Sum.elim_inr,Sum.elim_inl]
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [← Finset.sum_add_distrib,travel,mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [le_abs_self (expense p i + p.sum i),le_abs_self (expense p i - p.sum i)]

theorem usage_bound {B : ℝ}
    (hb : ∀ k, (e k).Bounded B) (hn : 0 ≤ μ) :
    8 * (∑ j, |usage e μ j|) ≤ B * Timeline.cost e μ n := by
  have hu : (∑ j, |usage e μ j|) ≤ ∑ k, μ k * ∑ j, |(e k).pay j| := by
    simp only [usage,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ (α := N))]
    apply Finset.sum_le_sum
    intro j _
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
      by rw [abs_mul,abs_of_nonneg (hn k)])
  apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 8)).trans
  rw [Finset.mul_sum,Timeline.cost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [if_pos (e k).time.isLt]
  have h : 8 * (∑ j, |(e k).pay j|) ≤ B * (e k).cost :=
    (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => abs_nonneg ((e k).change i)))
      (by norm_num : (0:ℝ) ≤ 8)).trans (hb k).2
  rw [mul_left_comm 8,mul_left_comm B]
  exact mul_le_mul_of_nonneg_left h (hn k)

theorem Represents.physical {B : ℝ} (hr : Represents I T e μ f)
    (hb : ∀ k, (e k).Bounded B) (hn : 0 ≤ μ) :
    16 * travel Finset.univ (List.ofFn f) ≤ B * Timeline.cost e μ n := by
  have h := physical_charges I (List.ofFn f)
  rw [hr.usage_eq] at h
  linarith only [h,usage_bound hb hn]

end VASS.Ordinary.Raw.Terminal.Retain
