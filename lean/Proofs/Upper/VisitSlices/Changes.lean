import Proofs.Upper.VisitSlices.Range
import Statements.RetainStock

/-! Changing the movements while keeping the letter and endpoints of each
visit does not change the availability of its pool at an interior cut. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping

variable {d P a b c i j k T L : ℕ} {G u v w : List (Arc d)} {C : Chunk d}
  {J : Journey d} {x y : Config d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m : List (Stock d)} {W : Finset (Fin d)}

theorem PoolAt.fixed (h : PoolAt G C D)
    (ha : D.first = E.first) (hb : D.last = E.last) (he : D.letter = E.letter) :
    PoolAt G C E := by
  unfold PoolAt at h ⊢
  rwa [ha,hb,he] at h

theorem PoolsAt.fixed (h : PoolsAt G C cs)
    (he : List.Forall₂ (fun D E => D.first = E.first ∧ D.last = E.last ∧ D.letter = E.letter)
      cs ds) : PoolsAt G C ds := by
  induction he with
  | nil => exact .nil
  | cons ht _ ih =>
    exact .cons ((h _ List.mem_cons_self).fixed ht.1 ht.2.1 ht.2.2) (ih h.drop)

theorem PoolsAt.changes (h : PoolsAt G C cs) (he : Retain.Changes W cs ds m) :
    PoolsAt G C ds := h.fixed he.fixed

end VASS.Ordinary.Raw.Terminal.Outer
