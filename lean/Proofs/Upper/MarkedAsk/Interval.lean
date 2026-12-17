import Statements.MarkedAsk
import Proofs.Upper.PaidVisits.Failure
import Proofs.Upper.MarkSchedule.Theorem

/-! Joining intervals and preserving the original entrance stock after a failed test. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Ledger Retain Greedy Greedy.Marks

variable {d P a b n m k e p q : ℕ} {X A I : Type} {G : List (Arc d)} {C : Chunk d}
    {T : Finset (Fin d)} {f : X → Visit d P} {Y : Stock d → List X → Prop}
    {mark : X → Finset A} {label : A → List X → I} {μ R : ℕ → ℕ}
    {x : Stock d} {u v t w : List X} {V : X}

theorem Interval.widen (h : Interval G C T f Y μ R p q n w) (hle : n ≤ m) :
    Interval G C T f Y μ R p q m w :=
  fun a b x hv hy hp => (h a b x hv hy hp).raise hle

theorem MarkRules.join (rule : MarkRules G C T f Y mark label μ R p q k e)
    (test : VisitTest G C P μ) (hr : Monotone R)
    (hu : Interval G C T f Y μ R p q n u) (hv' : Interval G C T f Y μ R p q m v) :
    Interval G C T f Y μ R p q (n+m) (u++v) := by
  intro a b x hv hy hp
  rw [List.map_append] at hv hp ⊢
  rw [moves_append] at hp
  obtain ⟨l,h₁,h₂⟩ := hv.divide
  exact Ask.append test.increasing hr h₁.le h₂.le
    (hu a l x h₁ (rule.split x u v hy).1 hp.first)
    (hv' l b _ h₂ (rule.split x u v hy).2 hp.last)

theorem MarkRules.trial (rule : MarkRules G C T f Y mark label μ R p q k e)
    (test : VisitTest G C P μ) (hr : Monotone R) {z : A} {gs hs : List (List X)}
    {S : Finset I} (hz : Marked mark z (gs++(V::t)::hs))
    (hu : Uses (label z) S (gs++(V::t)::hs))
    (hb : Greedy.Blocks (label z) S (k+1) ((V::t)::hs))
    (h : Interval G C T f Y μ R p q n (t++hs.flatten)) :
    Interval G C T f Y μ R p q (max e n+1) (gs.flatten ++ V::(t++hs.flatten)) := by
  intro a b x hv hy hp
  apply branch (r:=(f V).last)
  · intro j hi hj ht
    exact rule.success z gs V t hs S hz hu hb j hi hj ht a b x hv hy hp
  intro i hi _ hf
  rw [List.map_append,List.map_cons] at hv hp ⊢
  apply after_failure test hr hv hf hp
  obtain ⟨l,h₁,h₂⟩ := hv.divide
  have hy' : Y (x+(moves (gs.flatten.map f++[f V])).sum) (t++hs.flatten) := by
    have hr' := (rule.split x (gs.flatten++[V]) (t++hs.flatten) (by simpa using hy)).2
    simpa using hr'
  have hpay : Ledger.Paid T x (moves (gs.flatten.map f++[f V])++
      moves ((t++hs.flatten).map f)) := by
    rw [← moves_append,List.append_assoc,List.singleton_append]
    exact hp
  exact (h _ _ _ h₂.bounds.2.2 hy' hpay.last).inside hi le_rfl

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
