import Proofs.Upper.ReadingWidth.Cost
import Proofs.Upper.ReadingWidth.Theorem

/-! A local bound on the spread of the stored rows can replace the
sign condition in a prescribed high-rank request. All costs remain
uniform in the dimension and the scan index. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

theorem UniformRoom.family (hh : UniformRoom) : RoomFamily (fun _ r => 3 ≤ r) := by
  intro b e
  obtain ⟨f,g,u,h₀⟩ := hh b e
  refine ⟨f,g,u,?_⟩
  intro d r hr G H J C n L P s h U m hd hp hd' hp' hl hg hh hj hw _
  exact h₀ G H J C n L P s h U m hd hp hd' hp' hl hg hh hj hw hr

theorem width_price (hh : UniformRoom) (e b : ℕ) :
    ∃ c g, ∀ {d r : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
        (A : Chunk d) (n L P s h U : ℕ),
      3 ≤ r → d ≤ n → P ≤ n → d ≤ L → P ≤ L → G.length ≤ L →
      cycleSpace G ≤ H → SmallSpace H L → Supported J H →
      KernelFrame G H J A P L r s h U b → ¬WidePair A (elementary e n) →
      Priced G J A n L r s h U c g := by
  obtain ⟨c,g,hp⟩ := priced_product hh.family b
  obtain ⟨v,hv⟩ := stored_along
  obtain ⟨l,u,he⟩ := Reading.budget e v g
  refine ⟨c+1+u+1,l,?_⟩
  intro d r G H J A n L P s h U hr hd hn hd' hn' hl hg small hj ha ho
  let B := min s (elementary e n)
  let Q := readingBound d P B
  let M := L + storedSize d L s + elementary v (L+s) + Q
  let S := silentSpace H A.after
  let W := working S A.waiting
  let I := (J \ A.waiting) ∪ W
  have hL : L ≤ M := by unfold M; omega
  have hQ : Q ≤ M := Nat.le_add_left ..
  have hM : elementary v (L+s) ≤ M := by unfold M; omega
  obtain ⟨h₁,h₂⟩ := he d n L P s B hd hn hd' hn' (min_le_right ..) (min_le_left ..)
  obtain ⟨K,f,C,hK,hb,hs,hc,hA⟩ := reading_alphabet G A L P s h U hl ha.letters ha.good
  have hA' : Alphabet K Q := hA _ ho
  obtain ⟨hsmall,hlevel⟩ := hv G K H A.after A C f L s h U hd' small hs ha.good
    (Finset.Subset.refl _) ha.level
  have hspace : cycleSpace K ≤ S := hs.toExactMap.space hg
  have hsize : SmallSpace S M := StoredLevels.move_size hsmall
    ((elementary_mono _ (Nat.le_add_right ..)).trans hM)
  have hlev : ∀ u w z, C.word = u ++ w → Run K C.start u z → Level S M z.stock :=
    fun _ _ z he hr => StoredLevels.move_level (x := z) (hlevel _ _ _ he hr) hM
  obtain ⟨hI,hR,hu,hproj,late⟩ := ha.transfer hs hc hj hA' hL hlev
  have hw : C.waiting = A.waiting := by rw [← hs.forget]; rfl
  have hW : W ⊆ C.waiting := by rw [hw]; exact working_sub ..
  have hi : InactiveRows K C.start (C.waiting \ W) := by
    unfold W
    rw [← hw]
    exact inactive_rows hspace hc.run hs.supported
  have tests : J \ A.waiting ⊆ I \ A.waiting := fun i h =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (.inl h),(Finset.mem_sdiff.mp h).2⟩
  have hlen : K.length ≤ M := hK.trans (by unfold M; omega)
  have hv' : BoundUpdates K M := fun _ h i => (hb _ h i).trans (hn'.trans hL)
  have h₂' : 2 ≤ r := by omega
  have hprice := hp hr G K S J I W A C (d+Q) M Q s h U f h₂' (Nat.le_add_right ..)
    (Nat.le_add_left ..) (hd'.trans hL) hQ hlen hv' hspace hsize hI hR ha.good hs hW hi tests
    hu hproj late
  have h' : Priced G J A n M r s h U c l := by
    intro R p q z hR h₃ h₄ k h₅
    have hK' := Nat.succ_le_succ h₁
    obtain ⟨x,y,hxy,hb⟩ := hprice R p q z hR h₃ h₄
      ((Nat.add_le_add_left (Scan.width_mono d (Nat.add_le_add_right hK' z)) p).trans h₅)
    exact ⟨x,y,hxy,part_reply (hb.part.relax (selectionCost.mono le_rfl le_rfl hK' le_rfl)
      (selectionCost.mono le_rfl le_rfl hK' le_rfl) le_rfl)⟩
  exact h'.expand h₂' h₂

end VASS.Ordinary.Raw.Terminal.Outer
