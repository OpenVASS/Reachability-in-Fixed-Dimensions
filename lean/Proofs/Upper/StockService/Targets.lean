import Proofs.Upper.StockService.Theorem

/-! All private offers preserve the waiting coordinates. Consequently the
positive silent direction of a last chunk works on each remaining test set. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d L M N h F P B U k a b c i j p q : ℕ} {J T D W : Finset (Fin d)} {H : Space d}
  {G : List (Arc d)} {C : Chunk d} {u v m : List (Stock d)} {x y : Stock d}

theorem silent_offers (hg : cycleSpace G ≤ H) (ho : OfferedList G C a b m) :
    ∀ z ∈ m, z ∈ silentSpace H C.waiting := by
  intro z hz
  obtain ⟨_,_,_,_,_,I,hI,f,r,hf,_,rfl⟩ := ho.mem hz
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  obtain ⟨w,hw,he⟩ := hf i
  rw [← he]
  exact ⟨hg (closed_space hw.trace),fun j hj => by simp [liftRow,hw.zero j hj]⟩

theorem Late.available {r s l : ℕ} (hl : Late G H J C P B r k L s l U)
    (hd : D ⊆ J \ C.waiting) : ∃ z ∈ silentSpace H C.waiting, Available D z := by
  obtain ⟨u,_,hu,hv⟩ := hl.signs
  exact ⟨_,hu,hv.1,fun i hi => hv.2 i (hd hi)⟩

theorem Late.line {r s l : ℕ} (hl : Late G H J C P B r k L s l U)
    (hn : G.length ≤ L) (hv : BoundUpdates G L) (hg : cycleSpace G ≤ H)
    (ho : OfferedList G C a b m) (hp : Ledger.Paid D x m) (hd : D ⊆ J \ C.waiting)
    (hr : rankOn (silentSpace H C.waiting) D ≤ 1) :
    Service G C D x a b L h (4*d+2) m :=
  line_service hn hv ho hp (silent_offers hg ho) hr (hl.available hd)

end VASS.Ordinary.Raw.Terminal.Outer
