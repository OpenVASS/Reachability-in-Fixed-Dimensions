import Statements.PhysicalRequest
import Proofs.Upper.PhysicalRetention.Theorem
import Proofs.Upper.RequestStock.Theorem

/-! A fresh choice from the reduced entrance controls total movement
on every coordinate. Its cost and all later costs fit into the same
recurrence as the request mass. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K L : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t : List (Stock d)}
    {C : Visit d P} {cs ds : List (Visit d P)} {α : ℝ}

theorem renew_physical (h : PhysicalRetention G A P T K) (hc : C.Valid G A)
    (hr : Request T R (x+C.moves.sum) y) (ho : OfferedList G A C.first C.last q)
    (hb : Budget C.letter C.moves q) (hm : MeetsRequest T K x y q) :
    ∃ t, OfferedList G A C.first C.last t ∧ Budget C.letter C.moves t ∧
      MeetsRequest T K (reduce R x y q) y t ∧ 16*travel Finset.univ t ≤ K*mass T y := by
  obtain ⟨t,ht,hb',hg,he⟩ := h (replace C q) (valid_replace hc ho) (reduce R x y q) y
    (reduce_paid _ hm.paid hr.nonneg) hr.nonneg (reduce_exit _ hm.exit)
  exact ⟨t,ht,hb.trans hb',hg,he⟩

theorem prefix_accounts (h : Budget C.letter C.moves q)
    (ht : ∀ k, Preserves (moves (cs.take k)) (moves (ds.take k) ++ r.take k)) :
    ∀ k, Preserves (moves ((C::cs).take k))
      (moves ((replace C q::ds).take k) ++ ((C.moves.sum-q.sum)::r).take k) := by
  intro k
  cases k with
  | zero => exact .refl _
  | succ k => exact Retain.shuffle h.2 (ht k)

theorem physical_step (ha : 0 ≤ α) (hc : mass T y ≤ requestCost d K n * α)
    (ht : 16 * travel Finset.univ t ≤ K * mass T y)
    (hd : 16 * travel Finset.univ p ≤ requestCost d K n * α) :
    16 * travel Finset.univ (t++p) ≤ requestCost d K (n+1) * α := by
  have he : (1+(K:ℝ))*requestCost d K n ≤ requestCost d K (n+1) := by
    exact_mod_cast (Nat.le_add_left _ d).trans (requestCost.step d K n)
  rw [travel_append]
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K),ht,hd,
    mul_le_mul_of_nonneg_right he ha]

end VASS.Ordinary.Raw.Terminal.Retain
