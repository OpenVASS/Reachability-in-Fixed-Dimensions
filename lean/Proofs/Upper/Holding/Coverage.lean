import Proofs.Upper.Holding.Revision
import Proofs.Upper.Holding.Repeat

namespace VASS.Ordinary.Travel.Pricing

variable {d L M H R E W D m n q B C : ℕ} {I J K : Type}
  {t : Term d I J} {Q : Query d J} {b T : ℝ} {w u v f : List (Arc d)}
  {bs cs zs : List (List (Arc d))} {e y : Holding d}

variable [Fintype I]

namespace Holding

theorem Covered.mono (h : e.Covered t b T B W D m) (hb : B ≤ C) :
    e.Covered t b T C W D m := ⟨h.valid.mono hb,h.sub,by cases e <;> exact h.bound⟩

theorem Covered.start (h : t.Ready L R b) (hl : t.query.Small M) (m : ℕ) :
    (walk (copies t.query.word m) (M+M*L)).Covered t b T B W D m := by
  have hr := h.1.allowed
  have hv : (walk t.query.word (M+M*L)).sound t.query B := ⟨hr,hl.below h.1⟩
  exact ⟨hv.multiply m,.refl _,trivial⟩

theorem Covered.multiply (h : e.Covered t b T B W D m) (hq : 1 ≤ q) :
    (multiply q e).Covered t b (q*T) B W D (q*m) := by
  refine ⟨h.valid.multiply _,?_,?_⟩
  · rw [multiply_inventory,← copies_mul]
    exact sub_copies h.sub q
  · cases e with
    | walk => trivial
    | pile => exact Protected.repeat h.bound hq

theorem Covered.revise (h : e.Covered t b T B W D m) (hr : Revision t.query C e y f) :
    y.Covered t b T B W D m := by
  refine ⟨hr.sound h.valid,hr.sub.trans h.sub,?_⟩
  cases y with
  | walk => trivial
  | pile =>
    cases e with
    | walk => exact False.elim hr.change
    | pile => exact Protected.delete h.bound hr.change

theorem Covered.floor (h : e.Covered t b T B W D m) (ht : t.Ready L R b)
    (hm : 1 ≤ m) (hd : m ≤ D) (hr : D ≤ R) (hz : 0 ≤ T) :
    -T ≤ W * t.credit b m e.inventory := by
  cases e with
  | walk w M =>
    have he := ht.2.2 m hm (hd.trans hr) w (substitute_iff.mpr ⟨h.valid.1,h.sub⟩)
    exact (neg_nonpos.mpr hz).trans (mul_nonneg (Nat.cast_nonneg _) he)
  | pile => exact Protected.now h.bound hd

end Holding

end VASS.Ordinary.Travel.Pricing
