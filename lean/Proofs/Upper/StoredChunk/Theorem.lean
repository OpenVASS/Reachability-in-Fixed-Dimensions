import Proofs.Upper.StoredChunk.Project
import Proofs.Upper.StoredChunk.Support
import Proofs.Upper.InactiveRows.Theorem

/-! A stored chunk supplies the ledger and the ordinary visit test on
its active rows. The old silent space and all movement tests are
preserved, including the exact prefix debits. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}
variable {I : Finset (Fin d)} {i : Fin d} {M' a b T P : ℕ}
  {Y : Site d} {t : List (Site d)} {β : Stock d} {m₀ : List (Stock d)}
variable {C : Chunk d} {Q : List (Arc d)}

namespace Outer

theorem Payment.forget (hs : StoredChunk G K f D A C) (hp : Payment K J C B M T m₀) :
    Payment G J A B M T m₀ := by
  obtain ⟨t,ht,hl,he,hpaid⟩ := hp
  have hw : A.word.length = C.word.length := by
    rw [← hs.forget]
    exact List.length_map _
  refine ⟨t.map (Site.forget f),?_,by simpa using hl,?_,?_⟩
  · rw [hw]
    exact hs.peaks ht
  · rwa [Site.forget_moves]
  rw [Site.forget_moves,← hs.forget]
  exact hpaid

theorem stored_ledger : StoredLedger := by
  obtain ⟨c,hc⟩ := inactive_selection
  obtain ⟨e,he⟩ := actual_ledger
  refine ⟨c,e,?_⟩
  intro d G H A D L s h U r hd hl hv hg ha hD hr hp P V W E
  obtain ⟨K,f,C,hK,hv',hs,hu⟩ := stored_chunk hl hv ha hD
  have hV : cycleSpace K ≤ V := hs.toExactMap.space hg
  have hw : C.waiting = A.waiting := by rw [← hs.forget]; rfl
  have hD' : D ⊆ A.waiting := hD.trans ha.progress.1
  have hz : rankOn V A.waiting + rankOn H D = rankOn H A.waiting :=
    rankOn_silent H hD'
  have hr' : rankOn V C.waiting ≤ r+1 := by rw [hw];omega
  have h₁ : L ≤ P := Nat.le_add_left ..
  have h₂ : K.length ≤ P := hK.trans (Nat.le_add_right ..)
  have hv'' : BoundUpdates K P := fun _ h i => (hv' _ h i).trans h₁
  obtain ⟨m,hm⟩ := he K V C s h U P (hd.trans h₁) h₂ hv'' hV hu
  have hW : W ⊆ C.waiting := by rw [hw];exact working_sub ..
  refine ⟨K,f,C,m,hK,hv',hs,hu,hV,working_responsive V A.waiting,?_,?_,hm.keep hW,?_,?_⟩
  · unfold W
    rw [rank_working]
    exact hz
  · unfold W
    rw [silent_working]
    exact le_antisymm (fun _ h => ⟨h.1.1,h.2⟩)
      (fun _ h => ⟨⟨h.1,fun i hi => h.2 i (hD' hi)⟩,h.2⟩)
  · intro Q hq hQ
    have ht := (hc K V C P Q s r (hd.trans h₁) hq h₂ hQ hV hu.run hs.supported hu.entry hr hr').1
    rw [hw] at ht
    exact ht
  intro J M T hpay
  have hi : InactiveRows K C.start (C.waiting \ W) := by
    unfold W
    rw [← hw]
    exact inactive_rows hV hu.run hs.supported
  exact Payment.forget hs (hpay.guardRows hW hi)

end Outer
end VASS.Ordinary.Raw.Terminal
