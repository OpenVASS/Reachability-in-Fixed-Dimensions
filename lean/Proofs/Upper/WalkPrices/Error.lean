import Statements.WalkPrices
import Proofs.Upper.Ordered.Price
import Proofs.Upper.Box.Weights

namespace VASS.Ordinary.Journey
open Linear Linear.Ordered

variable {d c D L V E : ℕ} {G w : List (Arc d)} {H : Submodule ℝ (Stock d)}
    {A : Fin c → Row d} {p : ℕ}

variable {W : Journey d} {a b g : Stock d}

theorem amount (h : W.Old A a b D L V E) (he : Erased W.graph W.word g) (j : Fin d) :
    |(W.finish.stock j : ℝ) - (W.start.stock j : ℝ) - g j| ≤ (L*V : ℕ) := by
  obtain ⟨r,cs,hp,hr,hl,_,hc⟩ := he
  have hb := (effect_bound hr j V (fun e hmem => h.updates e hmem j)).trans
    (Nat.mul_le_mul_right _ (hl.trans h.length))
  have hn : |effect r j| ≤ ((L*V : ℕ) : ℤ) := by
    rw [← Int.natCast_natAbs];exact_mod_cast hb
  have hs : (W.finish.stock j : ℝ) =
      (W.start.stock j : ℝ) + ((effect W.word j : ℤ) : ℝ) := by
    exact_mod_cast h.run.effect_eq j
  rw [hs,effect_perm hp,effect_append,hc,Int.cast_add]
  rw [add_sub_cancel_left,add_sub_cancel_right]
  exact_mod_cast hn

theorem Old.balance (h : W.Old A a b D L V E) (he : Erased W.graph W.word g) (j : Fin d) :
    |a j + g j - b j| ≤ (error L V E : ℝ) := by
  have hx := abs_le.mp (h.entry j)
  have hy := abs_le.mp (h.exit j)
  have hz := abs_le.mp (amount h he j)
  simp only [error,Nat.cast_add,abs_le]
  constructor <;> linarith

theorem Old.start_low (h : W.Old A a b D L V E) (j : Fin d) : -(E : ℝ) ≤ a j := by
  linarith [le_trans (le_abs_self _) (h.entry j),Nat.cast_nonneg (α := ℝ) (W.start.stock j)]

theorem Old.finish_low (h : W.Old A a b D L V E) (j : Fin d) : -(E : ℝ) ≤ b j := by
  linarith [le_trans (le_abs_self _) (h.exit j),Nat.cast_nonneg (α := ℝ) (W.finish.stock j)]

end VASS.Ordinary.Journey
