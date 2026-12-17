import Proofs.Upper.MixedDescent.Edit

/-! The count of elementary updates depends only on the entry
parameter n. The current description enters their starting value. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Bounds Function

theorem room_bound (a u v : ℕ) : ∃ c, ∀ d n L, d ≤ n →
    let N := (elementary a)^[elementary v (d+n)] (3*L+3)
    room (elementary u N) ≤ (elementary c)^[elementary c n + 1] (n+L) := by
  have f := elementary_start (id : ℕ → ℕ)
  have g := f.elementary u
  have p := ((f.add f).add f).add (.const 3)
  have r := g.add ((((Within.const 2).mul g).add (.const 1)).mul g)
  have m := ((f.add f).elementary v).add (.const 1)
  obtain ⟨c,hc⟩ := ((p.add (f.elementary a)).add r).pair m
  have init (x) : 3*x+3 ≤ elementary c x := by
    have h : x+x+x+3 + elementary a x + room (elementary u x) ≤ elementary c x :=
      (hc x).1
    omega
  have step (x) : elementary a x ≤ elementary c x := by
    have h : x+x+x+3 + elementary a x + room (elementary u x) ≤ elementary c x :=
      (hc x).1
    omega
  have last (x) : room (elementary u x) ≤ elementary c x :=
    (Nat.le_add_left ..).trans (hc x).1
  refine ⟨c,?_⟩
  intro d n L hd N
  have count : elementary v (d+n)+1 ≤ elementary c n :=
    (Nat.succ_le_succ (elementary_mono v (Nat.add_le_add_right hd n))).trans (hc n).2
  have bound (k : ℕ) :
      (elementary a)^[k] (3*L+3) ≤ (elementary c)^[k+1] (n+L) := by
    induction k with
    | zero => exact (show 3*L+3 ≤ 3*(n+L)+3 by omega).trans (init _)
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact (step _).trans (elementary_mono c ih)
  have grow (x) : x ≤ elementary c x := (Nat.le_add_right ..).trans (elementary_ge _ _)
  have hN : N ≤ (elementary c)^[elementary c n] (n+L) :=
    (bound _).trans (iterate_nat_le grow count _)
  rw [iterate_succ_apply']
  exact (last N).trans (elementary_mono c hN)

end VASS.Ordinary.Raw.Terminal.Mixed
