import Proofs.Upper.DeferredVisits.Failure
import Proofs.Upper.PaidVisits.Ask

/-! On a failed end test use the actual plan through the tested visit. The remaining word keeps its entrance. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}

theorem failed (hc : VisitTest G A L μ) (hr : Monotone R)
    (h : Visits G A a (l+1) cs) (hl : l ≤ A.word.length) (hn : cs ≠ [])
    (hf : ¬AllRaised G A (R p) l) (hp : Ledger.Paid T x (moves cs)) :
    Ask G A T x a (l+1) cs μ R p q 0 :=
  Query.failed (immediate_test (unrestricted G A L) T hc) hr trivial h hl hn hf hp

theorem after_failure (hc : VisitTest G A L μ) (hr : Monotone R)
    (h : Visits G A a b (us++C::vs)) (hf : ¬AllRaised G A (R p) C.last)
    (hp : Ledger.Paid T x (moves (us++C::vs)))
    (hs : Ask G A T (x+(moves (us++[C])).sum) (C.last+1) b vs μ R p q k) :
    Ask G A T x a b (us++C::vs) μ R p q k :=
  Query.after_failure (immediate_test (unrestricted G A L) T hc) hr trivial h hf hp hs

theorem isolated (hc : VisitTest G A L μ) (hr : Monotone R)
    (hv : Visits G A a b [C]) (hp : Ledger.Paid T x (moves [C])) :
    Ask G A T x a b [C] μ R p q 1 :=
  Query.isolated (immediate_test (unrestricted G A L) T hc) hr trivial hv hp

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
