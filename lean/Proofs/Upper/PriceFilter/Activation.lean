import Proofs.Upper.PriceFilter.Prune

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}

theorem jump_large {k : Fin (n+1)} {hb : 0 ≤ B} {hδ : 0 < δ}
    (hk : 0 < k.val)
    (hj : (adjusted m a B δ hb hδ).rate k i < (adjusted m a B δ hb hδ).rate (k.val-1) i) :
    δ ≤ m k i := by
  by_contra h
  have hz : prune δ m k i = 0 := if_neg h
  let l : Fin n := ⟨k.val-1,by omega⟩
  have e : l.succ = k := Fin.ext (by dsimp [l]; omega)
  have he := price_step (prune δ m) l i
  rw [e,hz,add_zero,show l.val + 1 = k.val from congrArg Fin.val e] at he
  dsimp only [adjusted] at hj
  rw [show k.val - 1 = l.val from rfl,he] at hj
  exact (lt_irrefl _ hj)

theorem last_price_le (hm : 0 ≤ m) (i : I) :
    price m (n-1) i ≤ m (Fin.last n) i := by
  unfold price
  rw [Finset.sum_eq_single (Fin.last n)]
  · split
    · exact le_rfl
    exact hm _ _
  · intro k _ hk
    have : k.val ≠ n := fun e => hk (Fin.ext e)
    exact if_neg (by omega)
  simp

theorem active_large {hb : 0 ≤ B} {hδ : 0 < δ} (hm : 0 ≤ m)
    (hi : 0 < (adjusted m a B δ hb hδ).rate (n-1) i) :
    1 ≤ B * m (Fin.last n) i := by
  have hp : 1 ≤ B * price (prune δ m) (n-1) i := by
    dsimp only [adjusted,highPart] at hi
    split at hi
    · assumption
    exact (lt_irrefl _ hi).elim
  apply hp.trans
  apply mul_le_mul_of_nonneg_left _ hb
  exact (sub_nonneg.mp (prune_bounds hm hδ (n-1) i).1).trans (last_price_le hm i)

end VASS.Linear.Timeline
