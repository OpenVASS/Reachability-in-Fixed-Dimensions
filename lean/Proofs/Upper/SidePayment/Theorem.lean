import Proofs.Upper.SidePayment.Settle
import Proofs.Upper.AdvanceSupport.Scale

/-! Two disjoint complete sections reduce settlement to a request
on the smaller test set. The original tests need a reserve only at
the opening and at the boundaries in the second section. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Outer

variable {d P n K L a b i j h N B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {H : Space d} {D S R : Finset (Fin d)} {I : Letter d P} {C : Visit d P}
    {x y z w v : Stock d} {p q u r s t m g f : List (Stock d)}
    {cs ds es us vs bs : List (Visit d P)} {Ω : Finset (Letter d P)} {α β δ ε : ℝ}

theorem side_payment {c e : ℕ}
    (hs : OneSign (silentSpace H A.waiting) D S B)
    (hg : cycleSpace G ≤ H) (hr : PhysicalRetention G A P S K) (hd : S ⊆ D)
    (hu : Visits G A a b us) (hv : Visits G A b c vs) (hb : Visits G A c e bs)
    (ht : Greedy.Uses Visit.letter Ω (us++vs))
    (h₁ : Greedy.Full Visit.letter Ω vs) (h₂ : Greedy.Full Visit.letter Ω bs)
    (hp : Ledger.Paid D x (moves (us++vs++bs))) (hm : MassCap S x (us++vs) α)
    (hx : ∀ i ∈ D \ S, ((us.length+vs.length:ℕ):ℝ) * (sideFee K B*α) ≤ x i)
    (hy : RoomAt D S (x+(moves (us++vs)).sum) bs
      (((us.length+vs.length:ℕ):ℝ) * (sideFee K B*α))) :
    Settles G A D S x a b us (vs++bs) := by
  rw [moves_append] at hp
  have hold := hp.first.sub hd
  rw [moves_append] at hold
  obtain ⟨ds,p,q,t,hds,h⟩ := collect_split hs hg hr hu hold.first hm.left
  obtain ⟨es,g,f,m,_,h'⟩ := collect_split hs hg hr hv hold.last hm.right
  have huse : Greedy.Uses Visit.letter Ω us := fun C hC => ht C (List.mem_append_left _ hC)
  obtain ⟨u,ha,hpaid,hfree,he⟩ := h.pay_first h' huse h₁ hx
  obtain ⟨hneg,hpos⟩ := h.waiting h'
  obtain ⟨v,hv',hpaid',he'⟩ :=
    pay_last (Assigned.append h.second h'.second) ht h₂ hb hp.last hy hd hneg hpos
  have heq : x+(moves (us++vs)).sum-(q++f).sum = x+(moves ds++u).sum := by
    rw [← he.1,List.sum_append]
    abel
  rw [heq] at hpaid'
  refine ⟨ds,u++v,hds,h.length,h.paid,hfree,Assigned.append ha hv',?_,?_⟩
  · rw [← List.append_assoc]
    exact hpaid.append hpaid'
  rw [← List.append_assoc,moves_append,← List.append_assoc]
  apply (he.append (.refl _)).trans
  rw [List.append_assoc (moves ds++u)]
  exact (Preserves.refl _).append he'

end VASS.Ordinary.Raw.Terminal.Redemption
