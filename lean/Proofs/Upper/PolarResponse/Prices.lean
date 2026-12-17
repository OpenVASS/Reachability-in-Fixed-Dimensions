import Statements.PolarResponse
import Proofs.Upper.ShortStep.Even
import Proofs.Upper.PhysicalRetention.Theorem
import Proofs.Upper.StockService.Basic

/-! Apply the uniform estimate to the old return cones at exactly the
positions of the new visit. Only the private offers have to lift both
ways. The peak sites of an answer need only project back. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L M P n a b i j r k p q s h B N T : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y z : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}

namespace OfferStore

theorem lists (o : OfferStore G A K C) (hb : b ≤ C.word.length) :
    OfferedList G A a b m ↔ OfferedList K C a b m := by
  constructor
  · intro h
    induction h with
    | nil h => exact .nil h
    | cons hl hr hv _ ih => exact .cons hl hr ((o.offers _ (hr.trans hb) _).mp hv) (ih hb)
  intro h
  induction h with
  | nil h => exact .nil h
  | cons hl hr hv _ ih => exact .cons hl hr ((o.offers _ (hr.trans hb) _).mpr hv) (ih hb)

theorem service (o : OfferStore G A K C) (hb : b ≤ C.word.length)
    (h : Service K C S x a b M T N m) : Service G A S x a b M T N m := by
  obtain ⟨t,ht,hn,hp,hx⟩ := h
  obtain ⟨u,hu,he⟩ := o.lift a b M T t hb ht
  have hl := congrArg List.length he
  simp only [List.length_map] at hl
  exact ⟨u,hu,hl.le.trans hn,he.symm ▸ hp,he.symm ▸ hx⟩

theorem physical (o : OfferStore G A K C)
    (hg : BoundUpdates G L) (hh : 1 ≤ h) (hn : 10*h ≤ N)
    (hc : PricesAt G A.waiting S P L h) : PhysicalRetention K C P S N := by
  intro V hv x y hp hy he
  have ho := (o.lists hv.end_le).mpr hv.source
  have hi : ∀ j, V.first ≤ j → j ≤ V.last → ∀ z, OfferedAt G A j z → V.letter.admits z :=
    fun j hl hr z hz => hv.include_moves j hl hr z ((o.offers j (hr.trans hv.end_le) z).mp hz)
  obtain ⟨n,b,w,hm,hs,hf⟩ := record_positions ho hi
  let X : Positions d n P := ⟨G,A.waiting,V.letter,b,w⟩
  rw [← hm] at hp he ⊢
  obtain ⟨f,hf',hb,hr,hw⟩ := physical_plan (S := X) hs hg hp hy he hh hn (hc X x y rfl rfl hs)
  exact ⟨_,(o.lists hv.end_le).mp (hf f hf'),hb,hr,hw⟩

end OfferStore

theorem reuse_prices : ReusePrices := by
  obtain ⟨c,hc,hp⟩ := uniform_prices
  refine ⟨c+10+1,by omega,?_⟩
  intro d P L G K A C hd hP hl hg o S
  refine o.physical hg ?_ ?_ (hp G A.waiting S P L hd hP hl hg)
  · exact (show 1 ≤ L+c by omega).trans (selectionCost.ge ..)
  exact (Nat.mul_le_mul_left 10
    (selectionCost.mono (show c ≤ c+10 by omega) le_rfl le_rfl le_rfl)).trans
    (selectionCost.product (by decide : 2 ≤ 3) (by omega))

end VASS.Ordinary.Raw.Terminal.Outer
