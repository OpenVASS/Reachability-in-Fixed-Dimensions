import Proofs.Upper.PlanarStock.Position
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}

theorem closed_all {I : Sort*} {p : (Fin n → ℝ) → I → Prop}
    (h : ∀ i, IsClosed {a | p a i}) : IsClosed {a | ∀ i, p a i} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

theorem continuous_pos (m : Fin n → Stock d) (s : ℕ) (i : Fin d) :
    Continuous (fun a => pos m a s i) := by
  simp only [pos,beforeSum,sum_apply]
  apply continuous_finset_sum
  intro k _
  by_cases h : k.val < s
  · simp only [if_pos h,rescale,Pi.smul_apply,smul_eq_mul]
    exact (continuous_apply k).mul continuous_const
  simp only [if_neg h]
  exact continuous_const

theorem Feasible.closed (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d) :
    IsClosed {a | Feasible J α m a} := by
  have hp : IsClosed {a : Fin n → ℝ | ∀ k, 0 ≤ a k} :=
    closed_all fun k => isClosed_le continuous_const (continuous_apply k)
  have he : IsClosed {a | ∀ i, pos m a n i = (∑ k, m k) i} :=
    closed_all fun i => isClosed_eq (continuous_pos _ _ i) continuous_const
  have hv : IsClosed {a | ∀ i,
      (∑ k, variation (rescale m a k)) i ≤ (∑ k, variation (m k)) i} := by
    apply closed_all
    intro i
    apply isClosed_le _ continuous_const
    simp only [sum_apply,variation,rescale,Pi.smul_apply,smul_eq_mul]
    exact continuous_finset_sum _ fun k _ => ((continuous_apply k).mul continuous_const).abs
  have hk : IsClosed {a | ∀ i ∈ J, ∀ s, 0 ≤ α i + pos m a s i} :=
    closed_all fun i => closed_all fun _ => closed_all fun s =>
      isClosed_le continuous_const (continuous_const.add (continuous_pos m s i))
  convert hp.inter (he.inter (hv.inter hk)) using 1
  ext a
  exact ⟨fun h => ⟨h.positive,fun i => by rw [pos_full _ _ le_rfl,h.endpt],
    h.cost,h.paid⟩,fun ⟨h,e,v,k⟩ => ⟨h,(pos_full _ _ le_rfl).symm.trans (funext e),v,k⟩⟩

def weight (a : Fin n → ℝ) := ∑ k, a k

def square (a : Fin n → ℝ) := ∑ k, a k ^ 2

theorem continuous_weight : Continuous (weight (n := n)) :=
  continuous_finset_sum _ fun k _ => continuous_apply k

theorem continuous_square : Continuous (square (n := n)) :=
  continuous_finset_sum _ fun k _ => (continuous_apply k).pow 2

theorem compact_sublevel (J : Finset (Fin d)) (α : Stock d) (m : Fin n → Stock d) (x : ℝ) :
    IsCompact {a | Feasible J α m a ∧ weight a ≤ x} := by
  have hc := (Feasible.closed J α m).inter (isClosed_le continuous_weight
    (continuous_const (y := x)))
  apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := fun _ => x)).of_isClosed_subset hc
  rintro a ⟨ha,h⟩
  exact ⟨ha.positive,fun k => (single_le_sum (fun j _ => ha.positive j) (mem_univ k)).trans h⟩

end StockPath
end VASS.Ordinary.Raw.Terminal
