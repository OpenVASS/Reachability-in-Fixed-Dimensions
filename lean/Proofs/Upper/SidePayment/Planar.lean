import Statements.SideRequest
import Proofs.Upper.SidePayment.Request
import Proofs.Upper.LowFace.Direction
import Proofs.Upper.PlanarAsk.Theorem

/-! The rank gap gives the weak sign condition uniformly. An ordinary
planar request suffices after the two payments. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer

variable {d P n K L a b i j h N B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {H : Space d} {D S R : Finset (Fin d)} {I : Letter d P} {C : Visit d P}
    {x y z w v : Stock d} {p q u r s t m g f : List (Stock d)}
    {cs ds es us vs bs : List (Visit d P)} {Ω : Finset (Letter d P)} {α β δ ε : ℝ}

theorem side_request : SideRequest := by
  obtain ⟨c,hc⟩ := planar_ask
  obtain ⟨l,hl⟩ := side_sign
  refine ⟨c,l,?_⟩
  intro d P n K L a b e G A H D S μ R p q Ω x us C vs bs α U fee δ k
    hg hsmall hd hS hD hz hw hk hret ht hr hlength hbound hprice
    hu hv hb hn huse h₁ h₂ hx hp hcap hstart hroom hraised
  have hsg : OneSign U D S (elementary l (d+L)) :=
    hl H A.waiting D S hsmall hd hD hw
  have hs := side_payment hsg hg (hret S (Finset.Subset.refl _)) hd hu hv hb huse h₁ h₂
    hp hcap hstart hroom
  rw [List.append_assoc,List.cons_append]
  apply Settles.ask hs hu (hv.append hb) ht hr hraised
  intro ds hds hlen hpaid
  exact hc G A H S μ R p q hg hS hz hk (fun J hJ => (hret J hJ).forget)
    ht hr hlength hbound hprice _ _ _ ds hds (hlen.trans_le hn) hx hpaid

end VASS.Ordinary.Raw.Terminal.Redemption
