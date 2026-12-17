import Statements.MixedGapsAt

/-! The rank threshold used for six counters. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Tree

variable {d L : ℕ} {α : Type} {F : α → Journey d} {t : Tree d α}

theorem ready_four : t.ReadyAt F 4 L ↔ t.Valid F L := by
  induction t with
  | low s => simp only [ReadyAt, Valid]
  | high a => simp only [ReadyAt, Valid]
  | join s t ih jt => simp only [ReadyAt, Valid, ih, jt]

end VASS.Ordinary.Raw.Terminal.Mixed.Tree
