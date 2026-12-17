import Proofs.Upper.RoomPayment.Scan
import Proofs.Upper.ShiftOpening.Theorem
import Proofs.Upper.StockService.Targets

/-! For the last chunk the nominal opening can be taken in the silent space. The elementary increase is charged only to the error term. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
    {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
    {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
    {m : List (Stock d)} {α : Stock d} {v : Stock d}

theorem room_of_silent (hpay : SilentPayment d r) : RoomPayment d r := by
  intro b e
  obtain ⟨f,g,h⟩ := hpay b
  obtain ⟨u,shift⟩ := Redemption.shift_opening b e
  refine ⟨f,g,u,?_⟩
  intro G H J C n L P s h₀ U m hd hp hd' hp' hl hg hm hj hw hr hs late hm' R p q z hR hi hj' K hn
  obtain ⟨α,hα,ha,_⟩ := shift G H J C hd' hs hp' hl hg late
  have paid : Ledger.Paid (J \ C.waiting) α m :=
    (hm'.paid _).mono (fun i h => (ha i h).1)
  obtain ⟨x,y,hxy,t,ht,hl',he,ht'⟩ :=
    h G H J C n L P s h₀ U m α hd hp hd' hp' hl hg hm hj hw hr hs late
      hα hm'.source paid R p q z hR hi hj' hn
  exact ⟨x,y,hxy,t,ht,hl',he.1,ht'.mono (fun i h => (ha i h).2)⟩

theorem silent_scan (h : SilentPayment d r) : PaidScan d r :=
  room_scan (room_of_silent h)

theorem eight_from_silent (h : SilentPayment 8 3) : EightUpper :=
  eight_from_scan (silent_scan h)

end VASS.Ordinary.Raw.Terminal.Outer
