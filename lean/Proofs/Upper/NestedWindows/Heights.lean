import Proofs.Upper.NestedWindows.Pair
import Proofs.Upper.CarryBands.Price

/-! Build a monotone scale whose adjacent heights pay both the
site allowance and a lower call. The width of the scale is bounded
in the entering data with a constant independent of the index. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d r j k c f g L M U h p q z a b t s x y l i n N K B : ℕ}
    {P Q W : ℕ → ℕ → Prop} {R : ℕ → ℕ}

namespace NestedWindows
open Budget Function Bounds

def heights (a r L i : ℕ) := (F r)^[a*i] (L+L*L+a)

theorem heights_size (a : ℕ) :
    ∃ t, ∀ d r k L, 2 ≤ r → d ≤ L → k ≤ L*L → t ≤ L →
      heights a r L (Scan.width d k) ≤ twoCalls (r+1) L := by
  have e := elementary_start (id : ℕ → ℕ)
  have base := ((Within.const 4).mul e).add (.const 8)
  have len := (Within.const a).mul (base.pow (e.mul e))
  obtain ⟨c,hc⟩ := len.pair ((e.add (e.mul e)).add (.const a))
  refine ⟨c+2,?_⟩
  intro d r k L hr hd hk ht
  have h₁ : a * Scan.width d k ≤ elementary c L := by
    have h : Scan.width d k ≤ Scan.width L (L*L) :=
      (Scan.width_mono d hk).trans (Nat.pow_le_pow_left (by omega : 4*d+8 ≤ 4*L+8) _)
    exact (Nat.mul_le_mul_left _ h).trans (hc L).1
  have h₂ : L+L*L+a ≤ elementary c L := (hc L).2
  apply le_trans _ (cutoff_two (j := r+1) (by omega) ht)
  exact iter_both le_rfl (Nat.le_succ_of_le h₁) h₂

theorem heights_step (b c : ℕ) : ∃ a, ∀ r L, 2 ≤ r →
    let R := heights a r L
    StrictMono R ∧
    ∀ i, let M := selectionCost c r 1 (L+R i)
         L+L*L ≤ M ∧ elementary b M ≤ R (i+1) ∧ twoCalls r M ≤ R (i+1) := by
  obtain ⟨a,ha⟩ := carry_allowance (c+b+2)
  refine ⟨a,?_⟩
  intro r L hr R
  have low (i) : L+L*L+a ≤ R i := grow ..
  have next (i) : R (i+1) = (F r)^[a*1] (R i) := by
    unfold R heights
    rw [Nat.mul_succ,Nat.mul_one,Nat.add_comm _ a,iterate_add_apply]
  have cost (i) := ha L r 1 (R i) hr le_rfl
    (by have := low i;omega) (by have := low i;omega)
  refine ⟨strictMono_nat_of_lt_succ fun i => (cost i).1.trans_eq (next i).symm,?_⟩
  intro i M
  obtain ⟨N,_,hN,h₂⟩ := (cost i).2.2
  have hm : M ≤ N :=
    (selectionCost.mono (by omega : c ≤ c+b+2) le_rfl le_rfl le_rfl).trans hN
  have ht : twoCalls r N ≤ R (i+1) := h₂.trans_eq (next i).symm
  have h₃ : L+R i+c ≤ M := selectionCost.ge ..
  refine ⟨by have := low i;omega,?_,(iterate_nat_mono (F_mono r) 2 hm).trans ht⟩
  exact (selectionCost.compose hr le_rfl le_rfl).trans (hN.trans ((grow ..).trans ht))

end NestedWindows
end VASS.Ordinary.Raw.Terminal
