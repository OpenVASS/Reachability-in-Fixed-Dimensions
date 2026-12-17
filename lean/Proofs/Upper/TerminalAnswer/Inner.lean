import Statements.TerminalAnswer
import Proofs.Upper.Joint.Model

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Finset

variable {I J H X Y : Type} {U : I → Type} {d N P R W S Q T M B A l r : ℕ}
    {s c : I → ℕ} {F : Family I X J H U d s c} {x u h v : X → ℕ}
    [Fintype X]

open Visits

theorem planned {a : X → ℤ} (ha : 0 < read a h) (hb : (read a u).natAbs ≤ Q) :
    (T : ℤ) ≤ read a (combine T u h) + Q := by
  unfold combine
  rw [read_add,read_smul]
  have := le_mul_of_one_le_right (Int.natCast_nonneg T) (show 1 ≤ read a h by omega)
  omega

variable {V : Visits X Empty Y d l r} {b : Family.Private d l r → ℕ}

def innerCounts (b : Family.Private d l r → ℕ) (k : Fin l) (j : Fin r) := b (.inl (k,j))
def innerStocks (b : Family.Private d l r → ℕ) (k : Fin (l+1)) (i : Fin d) := b (.inr (k,i))

theorem row (V : Visits X Empty Y d l r) (k : Fin l) (i : Fin d) :
    read (V.equations (.inr (.inr (.inr (k,i))))) (Sum.elim h b) =
      (∑ j, (innerCounts b k j : ℤ) * V.column k j i) +
      ((innerStocks b k.castSucc i : ℤ) - innerStocks b k.succ i) := by
  rw [equations,read_pair,read_nil,zero_add,read_pair]
  congr 1
  · simp [Linear.read,Fintype.sum_prod_type,innerCounts,sum_ite_irrel,mul_comm]
  · simp [Linear.read,innerStocks,unitRow,sub_mul,sum_sub_distrib,ite_mul]

theorem inner (hb : Strict V.equations V.outputs (Sum.elim h b)) (hs : ∑ j, b j ≤ S)
    (hu : ∀ j, (read (V.O j) u).natAbs ≤ Q) :
    Inner V h (combine T u h) T S Q (innerCounts b) (innerStocks b) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [Family.Private,Fintype.sum_sum_type,Fintype.sum_prod_type,innerCounts,innerStocks] using hs
  · intro k j
    have hh := hb.2 (.inr (.inl (k,j)))
    simpa [outputs,Linear.read,unitRow,Fintype.sum_sum_type,ite_mul,innerCounts] using hh
  · intro k i hi
    have hh := hb.2 (.inr (.inr (k,⟨i,hi⟩)))
    simpa [outputs,Linear.read,unitRow,Fintype.sum_sum_type,ite_mul,innerStocks] using hh
  · intro i
    have hh := hb.1 (.inr (.inl i))
    simp [equations,Linear.read,unitRow,Fintype.sum_sum_type,ite_mul] at hh
    simp only [innerStocks,Linear.read]
    omega
  · intro i
    have hh := hb.1 (.inr (.inr (.inl i)))
    simp [equations,Linear.read,unitRow,Fintype.sum_sum_type,ite_mul,sum_neg_distrib] at hh
    simp only [innerStocks,Linear.read]
    omega
  · intro k i
    have hh := hb.1 (.inr (.inr (.inr (k,i))))
    rw [row] at hh
    omega
  · intro j
    have hh := hb.2 (.inl j)
    rw [outputs,read_pair,read_nil,add_zero] at hh
    exact hh
  · intro j
    apply planned _ (hu j)
    have hh := hb.2 (.inl j)
    rw [outputs,read_pair,read_nil,add_zero] at hh
    exact hh

end VASS.Ordinary.Raw.Terminal
