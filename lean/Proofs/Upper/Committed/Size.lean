import Statements.Committed
import Proofs.Upper.Conic.Pool

namespace VASS.Ordinary.Travel

open Linear Linear.Ordered

variable {d n p q K E L M B V T N : ℕ} {G w b : List (Arc d)}
  {W F : Finset (Fin d)} {x : Row d} {v : Stock d} {P : Pool d n}

theorem Committed.enlarge (h : Committed G W F p x L v) (hl : L ≤ M) :
    Committed G W F p x M v := by
  apply Conic.mono h
  rintro _ ⟨b,hb,rfl,h⟩
  refine ⟨b,{hb with length := hb.length.trans hl},rfl,fun k => ?_⟩
  obtain ⟨w,r,hw,hp,hr⟩ := h k
  exact ⟨w,r,hw,hp,hr.trans hl⟩

namespace Committed

theorem lift_lower (d L V M : ℕ) : L ≤ liftSize d L V M :=
  Nat.le_mul_of_pos_right L (Nat.pow_pos (Nat.succ_pos _))

theorem piece_lower (d L V M : ℕ) : L ≤ pieceSize d L V M := by
  apply (lift_lower d L V M).trans
  apply Nat.le_mul_of_pos_left
  unfold chunkSize box
  positivity

theorem cover_lower (d L V M : ℕ) : L ≤ coverSize d L V M := by
  have h : L ≤ L*L := by nlinarith
  exact (h.trans (Nat.mul_le_mul (lift_lower d L V M) (piece_lower d L V M))).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem excess (d L M E : ℕ) : E*L ≤ multiplier d L L M E :=
  ((Nat.mul_le_mul_left _ (cover_lower ..)).trans (Nat.le_succ _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem length (d L M E : ℕ) :
    multiplier d L L M E * L + L ≤ pieceSize d L L M + returnSize d L L M E := by
  rw [Nat.add_comm,multiplier,Nat.mul_assoc]
  exact Nat.add_le_add (piece_lower ..) (Nat.mul_le_mul_left _
    ((Nat.mul_le_mul_left _ (piece_lower ..)).trans (Nat.le_add_left ..)))

end Committed
end VASS.Ordinary.Travel
