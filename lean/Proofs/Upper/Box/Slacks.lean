import Proofs.Upper.Linear.Coefficients
import Proofs.Upper.Linear.Strict

/-! Homogeneous inequalities via a single nonnegative slack per row.
The bound does not involve the original solution or its bit size. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J] {M : ℕ}

def slacks [DecidableEq J] (A : J → I → ℤ) (j : J) : I ⊕ J → ℤ :=
  Sum.elim (A j) (fun k => if k = j then -1 else 0)

theorem read_slacks [DecidableEq J] (A : J → I → ℤ) (j : J) (x : I ⊕ J → ℕ) :
    read (slacks A j) x = read (A j) (fun i => x (.inl i)) - x (.inr j) := by
  simp [read,Fintype.sum_sum_type,slacks,ite_mul,sub_eq_add_neg]

theorem small_inequalities {A : J → I → ℤ} (hA : Fits M A) (hm : 1 ≤ M)
    (f : I → ℕ) (h : ∀ j, 0 ≤ read (A j) f) (i : I) (hi : 0 < f i) :
    ∃ g : I → ℕ, (∀ j, 0 ≤ read (A j) g) ∧ 0 < g i ∧
      Bounded (box (Fintype.card I + Fintype.card J) (Fintype.card J) M) g := by
  classical
  let x : I ⊕ J → ℕ := Sum.elim f fun j => (read (A j) f).toNat
  have hx : Kernel (slacks A) x := by
    intro j
    rw [read_slacks]
    change read (A j) f - ((read (A j) f).toNat : ℤ) = 0
    rw [Int.toNat_of_nonneg (h j),sub_self]
  have hs : Fits M (slacks A) := by
    rintro j (k|k)
    · exact hA j k
    · simp only [slacks,Sum.elim_inr]
      split <;> simp [hm]
  obtain ⟨v,hv,_,hp,hb⟩ := hs.rays.hit x hx (.inl i) hi
  rw [Fintype.card_sum] at hb
  refine ⟨fun k => v (.inl k),?_,hp,fun k => hb (.inl k)⟩
  intro j
  have he := hv j
  rw [read_slacks] at he
  exact (Int.natCast_nonneg _).trans (sub_eq_zero.mp he).ge

theorem box_mono {d m D N C : ℕ} (hd : d ≤ D) (hn : m ≤ N) (hc : M ≤ C) :
    box d m M ≤ box D N C := by
  apply le_trans _ (Nat.pow_le_pow_right (Nat.succ_pos _) hn)
  exact Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.succ_le_succ hd) hc))) _

end VASS.Linear
