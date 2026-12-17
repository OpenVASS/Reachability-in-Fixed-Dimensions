import Proofs.Upper.RoomRequests.Late
import Proofs.Upper.RankDefect.Loss
import Proofs.Upper.RankDefect.Theorem

/-! A room payment in dimension eight suffices for all residual
requests at predecessor index three. The larger pairs keep their
own uniform bound. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z : ℕ}

theorem room_rank_requests (hh : RoomPayment 8 3) (higher : HigherRequests) : RankRequests := by
  intro b
  obtain ⟨a,u,ha⟩ := room_late hh b
  obtain ⟨c,g,hc⟩ := higher b
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨l,hl⟩ := (e.elementary u).add (e.elementary g)
  refine ⟨a+c,l,?_⟩
  intro d G H J C n L r s h U hr hd hd' hn hv hg hj hw hB ho hs
  have ht : elementary u n + elementary g n ≤ elementary l n := hl n
  by_cases high : 4 ≤ r
  · exact (hc G H J C n L r s h U high hd hd' hn hv hg hj hw hB ho hs).relax
      (Nat.le_add_left ..) ((Nat.le_add_left ..).trans ht)
  have he : r = 3 := by omega
  obtain ⟨he',P,hp,hp',hP,_⟩ := hs.eight hg hj hw ho he
  subst d r
  exact (ha G H J C n L P s h U (by omega) hd hp hd' hp' hn hv hg hj hw hP).relax
    (Nat.le_add_right ..) ((Nat.le_add_right ..).trans ht)

end VASS.Ordinary.Raw.Terminal.Outer

namespace VASS.Ordinary.Raw.Terminal.Mixed.Pair

open Travel Chain Linear Linear.Ordered Linear.Grouping Outer

variable {d n L U s h a b c g p q r k : ℕ} {top : Bool}
    {P : Journey d → Prop} {e : Entry} {j : Job d}
    {R : ℕ → ℕ} {A : Middle d}

theorem paired_room (hh : RoomPayment 8 3) (higher : HigherRequests) :
    EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex :=
  paired_requests (room_rank_requests hh higher)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
