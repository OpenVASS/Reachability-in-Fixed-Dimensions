import Proofs.Upper.Carry.Step
import Proofs.Upper.FiniteDescent.Theorem
import Proofs.Upper.Descent.Theorem

/-! The lower call through rank five. Both the number of inherited
occurrences and the physical width are allowed to vary with the input. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed

open Budget

theorem carry_five : CarryFive := by
  obtain ⟨a,ha⟩ := opening_bound 0
  obtain ⟨b,hb⟩ := Carry.step
  obtain ⟨c,hc⟩ := elementary_descent a b
  refine ⟨c,?_⟩
  intro d L α F t ht
  let n := opening d L
  have hn : n ≤ elementary a L := ha d L ht.dim
  have hl : L ≤ n := Nat.le_add_right ..
  obtain ⟨w,hw,hu⟩ := Carry.start ht
  exact hc L n (fun K => t.Answer F L K) (Carry.Live F t L) hn
    ⟨L,hl,w,hw,hu⟩ (fun _ _ => hb ht (ht.dim.trans hl))

theorem carry_closed {r : ℕ} {pay : ℕ → ℕ} (h : Carry r pay)
    {d L : ℕ} {s : Chain d} (hp : s.Problem L) (he : Chain.above r s = 0) :
    s.Closed (pay L) := by
  let t : Tree d (Journey d) := .low s
  have hi : t.Input id r L :=
    ⟨hp.positive,hp.dim,⟨hp.ready,he⟩,hp.size,hp.first,hp.last⟩
  obtain ⟨K,hk,_,_,_,_,_,openRun⟩ := h id t hi
  exact Chain.Exec.weaken (openRun (fun _ e => (List.not_mem_nil e).elim)) hk

end VASS.Ordinary.Raw.Terminal.Mixed
