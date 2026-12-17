import Statements.IndexedDescent
import Proofs.Upper.FiniteDescent.Count

/-! The index j is shared by all the rounds at the current level.
The additive entry value is charged once at each round. -/

namespace VASS.Budget

open Ordinary Function

theorem indexed_descent : IndexedDescent := by
  intro a b
  obtain ⟨c,hc⟩ := entry_width a b
  refine ⟨c+1,?_⟩
  intro j s n goal live hj hn start step
  obtain ⟨x,hx,w,hw,hs⟩ := start
  let R : Estimate := fun x y => y ≤ (F j)^[elementary b n] (n+x)
  have paid : Paid j (elementary b n + 1) n R := by
    intro u v z h hu hz
    rw [iterate_succ_apply]
    exact le_trans h (iterate_nat_mono (F_mono j) _
      ((F_two_add hz hu).trans (F_index hj z)))
  obtain ⟨y,hy,ok⟩ := descent_rounds (R := R) step hw hs hw
  obtain ⟨_,he⟩ := hc s n hn
  have he' : n+1 ≤ elementary c s :=
    (Nat.succ_le_succ ((Nat.le_add_right ..).trans (elementary_ge b n))).trans he
  have hl := (Nat.le_succ _).trans he'
  have h := paid.rounds (n+1) hy (hx.trans hl) hl
  have count := (F_two_mul he he').trans (elementary_step c s)
  refine ⟨y,h.trans ?_,ok⟩
  exact iter_both (le_refl j) (Nat.le_succ_of_le count) (elementary_index (Nat.le_succ _) _)

end VASS.Budget
