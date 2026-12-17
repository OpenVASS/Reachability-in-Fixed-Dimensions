import Proofs.Upper.RangeService.Pair
import Proofs.Upper.SupplyStock.Cap

/-! A range of controlled growth needs no new scale request when at most two
stocks are tested. For an exceptional terminal chunk its own silent direction
supplies the positivity assumption. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d P a b c i j k h B K L N n M : ℕ} {G : List (Arc d)} {C : Chunk d}
  {H : Space d} {D E : Visit d P} {cs ds es : List (Visit d P)}
  {m u v : List (Stock d)} {T W : Finset (Fin d)} {x y : Stock d} {α β : ℝ}

theorem regular_pair (hl : G.length ≤ M) (hv : BoundUpdates G M) (hg : cycleSpace G ≤ H)
    (ht : ∃ z ∈ silentSpace H C.waiting, Available T z) (hne : T.Nonempty) (hc : T.card ≤ 2)
    (hB : pieces d n K L * (4*d+2) ≤ M) (hs : Visits G C a b cs)
    (hp : Ledger.Paid T x (moves cs)) (hr : Regular T K x cs) (hk : 1 ≤ K)
    (hn : cs.length ≤ n) (hmax : MassCap T x cs β) (hb : β ≤ L * Ledger.mass T x) :
    ∀ i j, i ≤ a → b ≤ j+1 → i ≤ j → Service G C T x i j M h (cs.length*M) (moves cs) :=
  easy_pair hl hv hg ht hc hB hs hp (hr.slow hp hk hn hne hmax hb)

theorem Late.easy_pair {r k s t U l : ℕ}
    (ha : Late G H W C P L r k l s t U) (hsu : T ⊆ W \ C.waiting)
    (hl : G.length ≤ M) (hv : BoundUpdates G M) (hg : cycleSpace G ≤ H)
    (hc : T.card ≤ 2) (hB : B*(4*d+2) ≤ M) (hs : Visits G C a b cs)
    (hp : Ledger.Paid T x (moves cs)) (he : Easy T B x cs) :
    ∀ i j, i ≤ a → b ≤ j+1 → i ≤ j → Service G C T x i j M h (cs.length*M) (moves cs) :=
  Outer.easy_pair hl hv hg (ha.available hsu) hc hB hs hp he

end VASS.Ordinary.Raw.Terminal.Outer
