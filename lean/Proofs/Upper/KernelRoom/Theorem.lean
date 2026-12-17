import Proofs.Upper.KernelRoom.Price
import Proofs.Upper.KernelRoom.Transfer

/-! The exact product and its new prescribed level cost one elementary
padding of the local size. The width of the interval depends on n
alone. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}

namespace KernelFrame

private structure Input where
  d : ℕ
  L : ℕ
  s : ℕ
  dim : d ≤ L

theorem cost (v : ℕ) :
    ∃ e, ∀ d L s, d ≤ L → L + storedSize d L s + elementary v (L+s) ≤ elementary e (L+s) := by
  have h := elementary_start (fun x : Input => x.L+x.s)
  have hl : Bounds.Within (elementaryFamily (fun x : Input => x.L+x.s)) Input.L :=
    h.lower fun _ => Nat.le_add_right ..
  have hd := hl.lower Input.dim
  have hs : Bounds.Within (elementaryFamily (fun x : Input => x.L+x.s)) Input.s :=
    h.lower fun _ => Nat.le_add_left ..
  obtain ⟨e,he⟩ := (hl.add (Placed.storeBound hd hl hs)).add (h.elementary v)
  exact ⟨e,fun d L s hd => he ⟨d,L,s,hd⟩⟩

end KernelFrame

theorem kernel_family {Q : ℕ → ℕ → Prop} (hh : RoomFamily Q) :
    ∀ b, ∃ c g, ∀ {d r : ℕ}, Q d r → KernelRate d r b c g := by
  intro b
  obtain ⟨c,g,hp⟩ := priced_product hh b
  obtain ⟨v,hv⟩ := stored_along
  obtain ⟨e,he⟩ := KernelFrame.cost v
  refine ⟨c+1+e+1,g,?_⟩
  intro d r hQ G H J A n L P s h U hr hd hn hd' hn' hl hg small hj ha ho
  let M := L + storedSize d L s + elementary v (L+s)
  let S := silentSpace H A.after
  let W := working S A.waiting
  let I := (J \ A.waiting) ∪ W
  have hL : L ≤ M := by unfold M; omega
  have hM : elementary v (L+s) ≤ M := Nat.le_add_left ..
  obtain ⟨K,f,C,hK,hb,hs,hc⟩ := stored_chunk hl ha.letters.1 ha.good (Finset.Subset.refl _)
  obtain ⟨hsmall,hlevel⟩ := hv G K H A.after A C f L s h U hd' small hs ha.good
    (Finset.Subset.refl _) ha.level
  have hspace : cycleSpace K ≤ S := hs.toExactMap.space hg
  have hsize : SmallSpace S M := StoredLevels.move_size hsmall
    ((elementary_mono _ (Nat.le_add_right ..)).trans hM)
  have hlev : ∀ u w z, C.word = u ++ w → Run K C.start u z → Level S M z.stock :=
    fun _ _ z he hr => StoredLevels.move_level (x := z) (hlevel _ _ _ he hr) hM
  obtain ⟨hI,hR,hu,hproj,late⟩ :=
    ha.transfer hs hc hj (hs.alphabet ho _ ha.letters) hL hlev
  have hw : C.waiting = A.waiting := by rw [← hs.forget]; rfl
  have hW : W ⊆ C.waiting := by rw [hw]; exact working_sub ..
  have hi : InactiveRows K C.start (C.waiting \ W) := by
    unfold W
    rw [← hw]
    exact inactive_rows hspace hc.run hs.supported
  have tests : J \ A.waiting ⊆ I \ A.waiting := fun i h =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (.inl h),(Finset.mem_sdiff.mp h).2⟩
  have hlen : K.length ≤ M := hK.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have hv' : BoundUpdates K M := fun _ h i => (hb _ h i).trans (hn'.trans hL)
  exact (hp hQ G K S J I W A C n M P s h U f hr hd hn (hd'.trans hL) (hn'.trans hL)
    hlen hv' hspace hsize hI hR ha.good hs hW hi tests hu hproj late).expand hr (he d L s hd')

theorem kernel_room (hh : RoomPayment d r) : KernelRoom d r := by
  have h : RoomFamily (fun j k => j = d ∧ k = r) := by
    intro b e
    obtain ⟨f,g,u,h₀⟩ := hh b e
    refine ⟨f,g,u,?_⟩
    rintro j k ⟨rfl,rfl⟩
    exact h₀
  intro b
  obtain ⟨c,g,hcg⟩ := kernel_family h b
  exact ⟨c,g,hcg ⟨rfl,rfl⟩⟩

theorem kernel_uniform (hh : UniformRoom) : UniformKernelRoom := by
  apply kernel_family (Q := fun _ r => 3 ≤ r)
  intro b e
  obtain ⟨f,g,u,h₀⟩ := hh b e
  refine ⟨f,g,u,?_⟩
  intro d r hr G H J C n L P s h U m hd hp hd' hp' hl hg hh hj hw _
  exact h₀ G H J C n L P s h U m hd hp hd' hp' hl hg hh hj hw hr

end VASS.Ordinary.Raw.Terminal.Outer
