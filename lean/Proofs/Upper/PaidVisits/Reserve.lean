import Proofs.Upper.DeferredVisits.Reserve
import Proofs.Upper.PaidVisits.Ask

/-! Join a selected prefix to a pooled suffix. The protected total and variation are those of the whole interval. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}

theorem reserve {m : List (Stock d)}
    (hc : VisitTest G A L μ) (hr : Monotone R)
    (hu : Visits G A a C.first us) (hv : Visits G A C.first b (C::vs))
    (ht : AllRaised G A (R q) C.last)
    (hm : Ledger.Assigned Visit.letter Letter.generates (C::vs) m)
    (hl : ds.length = us.length) (hp : Ledger.Paid T x (moves ds++m))
    (he : Preserves (moves (us++C::vs)) (moves ds++m))
    (hs : Ask G A T x a C.first ds μ R p q k) :
    Ask G A T x a b (us++C::vs) μ R p q k :=
  Query.reserve (immediate_test (unrestricted G A L) T hc) hr hu hv ht hm
    (fun _ => ⟨⟨fun he => (he rfl).elim,fun _ _ _ _ => trivial⟩,fun _ _ => trivial⟩) hl hp he hs

theorem reserved_prefix : ReservedPrefix := by
  intro d L G A T x μ R K a b p q k Ω us C vs hk hK hc hr hv hu hf hp ht ih
  exact Query.reserved_prefix hk hK (immediate_test (unrestricted G A L) T hc) hr hv hu hf hp ht ih

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
