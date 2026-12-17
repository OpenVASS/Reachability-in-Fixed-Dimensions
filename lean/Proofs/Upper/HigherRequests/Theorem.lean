import Proofs.Upper.HigherRequests.Interval
import Proofs.Upper.RankDefect.Loss
import Proofs.Upper.RankDefect.Theorem

/-! In the first rank pair the residual request has exactly four
projected and three silent dimensions. The existing paid request for
this case can share a uniform bound with every higher rank. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a f g z : ℕ}

theorem price_late (hh : FullPayment d r) (b : ℕ) :
    ∃ c g, ∀ (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (n L P s h U : ℕ),
      2 ≤ r → d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L → BoundUpdates G L →
      cycleSpace G ≤ H → Supported J H → Responsive J H →
      Late G H J C P (elementary b (L+s)) r (d+P+1) L s h U →
      Priced G J C n L r s h U c g := by
  obtain ⟨c,g,hc⟩ := last_request (hard_of_full hh) b
  obtain ⟨l,hl⟩ := window_budget d g
  refine ⟨c,l,?_⟩
  intro G H J C n L P s h U hr hd hp hd' hp' hlength hv hg hj hw h₀
  have hk := (hl n P hd hp).2.1
  apply Priced.of_request hk
  intro R p q hR h₁ h₂
  subst s h
  exact hc G H J C n L P U R p q _ hd hp hd' hp' hlength hv hg hj hw hr hR hk h₀

theorem rank_requests (hh : FullPayment 8 3) (higher : HigherRequests) : RankRequests := by
  intro b
  obtain ⟨a,u,ha⟩ := price_late hh b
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

theorem paired_higher (hh : FullPayment 8 3) (higher : HigherRequests) :
    EvenBound ∧ SearchBound evenCase floorIndex ∧
    CeilingBound ∧ SearchBound allCases ceilingIndex :=
  paired_requests (rank_requests hh higher)

end VASS.Ordinary.Raw.Terminal.Mixed.Pair
