import Proofs.Upper.MarkedAsk.Interval

/-! A uniform test count for a marked visit word. The charge is independent of the length of the word. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Ledger Retain Greedy Greedy.Marks

variable {d P a b n m k e p q : ℕ} {X A I : Type} {G : List (Arc d)} {C : Chunk d}
    {T : Finset (Fin d)} {f : X → Visit d P} {Y : Stock d → List X → Prop}
    {mark : X → Finset A} {label : A → List X → I} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List X} {V : X}

theorem MarkRules.apply_schedule (rule : MarkRules G C T f Y mark label μ R p q k e)
    (test : VisitTest G C P μ) (hr : Monotone R)
    (hw : Schedule mark label k w n) :
    Interval G C T f Y μ R p q (n*(e+1)) w := by
  induction hw with
  | plain h => exact (rule.plain _ h).widen (by simp)
  | single V =>
    intro a b x hv _ hp
    rw [List.map_singleton] at hv hp ⊢
    exact (isolated test hr hv hp).raise (by simp)
  | join _ _ ih₁ ih₂ =>
    rw [Nat.add_mul]
    exact rule.join test hr ih₁ ih₂
  | trial hz hu hb _ ih =>
    exact (rule.trial test hr hz hu hb ih).widen (by rw [Nat.succ_mul]; omega)
  | widen _ h ih => exact ih.widen (Nat.mul_le_mul_right _ h)

theorem marked_ask : MarkedAsk := by
  intro d P X A I _ _ G C T f Y mark label μ R p q k e test hr rule w
  exact rule.apply_schedule test hr (mark_schedule mark label k w)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
