import Statements.ReducedIndex
import Proofs.Upper.RankPass.Theorem

/-! Every internal framed graph fits the entry bound. At the top
this is only needed one rank above the direct allowance. -/

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Budget Linear Linear.Ordered Linear.Grouping

variable {d r b t L X N w n a k : ℕ} {top : Bool} {P : Journey d → Prop} {s : Chain d}
  {e : Entry} {u : Tree d (Job d)} {j : Job d}

theorem Good.allowance (h : Good top r b P e X j) (ho : j.tier ≠ .original)
    (hd : d ≤ n) (hc : e.cap ≤ n) (hr : r ≤ k+3) (ht : top = true → r ≤ k+2) :
    RankAllowance (dimension j.space) j.visit.graph.length d k (2*n+1) := by
  have hv := h.1
  unfold Valid at hv
  cases tier : j.tier with
  | original => exact (ho tier).elim
  | last =>
    simp only [tier] at hv
    exact .inl (hv.2.2.1.le.trans hr)
  | framed =>
    simp only [tier] at hv
    have hs : dimension j.space = r+1 := hv.2.2.1
    cases top with
    | true => exact .inl (hs.le.trans (Nat.succ_le_succ (ht rfl)))
    | false =>
      have := (h.2 rfl).2 tier
      exact .inr ⟨by omega,by omega⟩

theorem available_scans :
    ∃ a, ∀ top r k, 2 ≤ k → r ≤ k+3 → (top = true → r ≤ k+2) → Paced top r k a := by
  obtain ⟨a,ha⟩ := priced_bands
  refine ⟨a,?_⟩
  intro top r k hk hr ht I fi d b X n P e J _ hx hd he hc hi ho hj
  right
  apply ha _ _ _ _ hx hd hi hk
  · exact fun i => ((hj i).1.prepare (ho i) he le_rfl).1
  intro i C _
  exact ((hj i).allowance (ho i) hd hc hr ht).selectable (J i).active C

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
