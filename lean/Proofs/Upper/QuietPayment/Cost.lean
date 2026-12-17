import Proofs.Upper.PaidAlphabet.Theorem
import Proofs.Upper.ActualLedger.Bound

/-! Scale exponents use only the entering alphabet. The site count may also use the size of the current graph. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
    {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
    {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
    {m : List (Stock d)} {α : Stock d} {v : Stock d}

open Retain

open Budget Bounds Function

theorem alphabet_budget (g : ℕ) : ∃ a, ∀ d n P, d ≤ n → P ≤ n →
    let w := elementary g n+1
    let k := elementary a n+1
    w ≤ k ∧ Alphabet.testCost d w (Fintype.card (Letter d P)) ≤ k := by
  obtain ⟨c,hc⟩ := letters_bound
  have f := elementary_start (id : ℕ → ℕ)
  have w := (f.elementary g).add (.const 1)
  have u := ((f.add f).elementary c).add (.const 1)
  have v := (((Within.const 2).mul f).add (.const 2)).mul ((f.add w).add (.const 4))
  obtain ⟨a,ha⟩ := w.add (v.pow u)
  refine ⟨a,?_⟩
  intro d n P hd hp W K
  have hh : W + Alphabet.testCost n W (elementary c (n+n)) ≤ elementary a n := ha n
  have hn := (hc d P).trans (elementary_mono c (Nat.add_le_add hd hp))
  have ht : Alphabet.testCost d W (Fintype.card (Letter d P)) ≤
      Alphabet.testCost n W (elementary c (n+n)) := by
    unfold Alphabet.testCost
    apply le_trans (Nat.pow_le_pow_left (show Alphabet.testBase d W ≤ Alphabet.testBase n W from
      Nat.mul_le_mul (by omega) (by omega)) _)
    exact Nat.pow_le_pow_right (Alphabet.base_pos ..) (by omega)
  unfold K
  omega

theorem site_total {X : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hn : n ≤ X+c) :
    n * selectionCost c r k X ≤ selectionCost (c+1) r k X := by
  have hn' := hn.trans (selectionCost.ge c r k X)
  apply ((F_two_mul hn' le_rfl).trans (F_index hr _)).trans
  have h : c*k+1 ≤ (c+1)*k := by rw [Nat.succ_mul]; omega
  unfold selectionCost
  apply le_trans _ (iter_both (le_refl r) h le_rfl)
  rw [iterate_succ_apply']
  exact F_mono _ (iter_both le_rfl le_rfl (by omega))

end VASS.Ordinary.Raw.Terminal.Outer
