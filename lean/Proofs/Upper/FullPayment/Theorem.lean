import Statements.FullPayment
import Proofs.Upper.LocalPrivate.Theorem
import Proofs.Upper.ActualLedger.Free

/-! A component of maximal projected rank has the entire ambient image.
Otherwise private peak selection meets every debit test with no scale loss. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

theorem full_or_local (hg : cycleSpace G ≤ H) (hr : rankOn H W ≤ r+1) :
    FullSlot G H W ∨ ∀ Z, Slot G Z → rankOn (cycleSpace Z.graph) W ≤ r := by
  by_cases h : ∀ Z, Slot G Z → rankOn (cycleSpace Z.graph) W ≤ r
  · exact .inr h
  push Not at h
  obtain ⟨Z,hZ,hh⟩ := h
  exact .inl ⟨Z,hZ,equal_space (Submodule.map_mono ((cycleSpace_mono hZ.sub).trans hg))
    (hr.trans hh)⟩

theorem FullSlot.restrict (hs : FullSlot G H W) (hw : V ⊆ W) :
    FullSlot G H V := by
  obtain ⟨Z,hZ,he⟩ := hs
  have eq (U : Space d) : (U.map (mask W)).map (mask V) = U.map (mask V) := by
    have h (x : Stock d) : mask V (mask W x) = mask V x := by
      funext i
      by_cases hi : i ∈ V
      · simp [mask_apply,hi,hw hi]
      · simp [mask_apply,hi]
    apply le_antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,(h x).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,h x⟩
  exact ⟨Z,hZ,(eq _).symm.trans ((congrArg (fun D : Space d => D.map (mask V)) he).trans
    (eq _))⟩

theorem FullRoute.fullSlot (hf : FullRoute G H C n) (hw : Run G C.start C.word C.finish) :
    FullSlot G H C.waiting :=
  hf G ((RouteSupport.all hw.subset).initial (List.take_prefix ..))

theorem FullRoute.mono {m : ℕ} (hf : FullRoute G H C n) (hn : n ≤ m) :
    FullRoute G H C m := by
  intro K hK
  have hu : C.word.take n <+: C.word.take m := by
    simpa only [List.take_take,min_eq_left hn] using List.take_prefix n (C.word.take m)
  exact hf K (hK.initial hu)

theorem route_low (hg : cycleSpace G ≤ H) (hr : rankOn H C.waiting ≤ r+1)
    (hn : ¬FullRoute G H C n) :
    ∃ K, RouteSupport G C.start.pc (C.word.take n) K ∧
      ∀ Z, Slot K Z → rankOn (cycleSpace Z.graph) C.waiting ≤ r := by
  unfold FullRoute at hn
  push Not at hn
  obtain ⟨K,hK,he⟩ := hn
  exact ⟨K,hK,(full_or_local ((cycleSpace_mono hK.graph).trans hg) hr).resolve_left he⟩

theorem local_payment :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (J : Finset (Fin d))
      (C : Chunk d) (L s h U r E T : ℕ) (m : List (Stock d)),
      d ≤ L → G.length ≤ L → BoundUpdates G L → C.Good G s h U → 2 ≤ r →
      (∃ K, RouteSupport G C.start.pc C.word K ∧
        ∀ Z, Slot K Z → rankOn (cycleSpace Z.graph) C.waiting ≤ r) →
      ActualLedger G H C E m → Payment G J C E (selectionCost c r (d+1) (L+s)) T m := by
  obtain ⟨c,hc⟩ := route_paid
  refine ⟨c,?_⟩
  intro d G H J C L s h U r E T m hd hl hv hu hr hz hm
  obtain ⟨t,ht,hn,he,hp⟩ := hc G C L s r T m hd hl hv hu.run hu.entry hr hz hm.source
  exact ⟨t,ht,hn,he.1,hp _ _ (hm.paid _)⟩

theorem hard_of_full (hh : FullPayment d r) : HardPayment d r := by
  intro b e
  obtain ⟨f,g,hf⟩ := hh b e
  obtain ⟨c,hc⟩ := local_payment
  refine ⟨f+c,g,?_⟩
  intro G H J C n L P s h U m hd hp hd' hp' hl hg hj hw hr h₀ E ha hn R p q z hR hs ht K hq
  by_cases hZ : FullRoute G H C C.word.length
  · obtain ⟨u,v,huv,hpay⟩ := hf G H J C n L P s h U m hd hp hd' hp' hl hg hj hw hr h₀ hZ ha
      hn R p q z hR hs ht hq
    exact ⟨u,v,huv,hpay.relax (selectionCost.mono (Nat.le_add_right ..) le_rfl le_rfl le_rfl)
      le_rfl⟩
  have hv : BoundUpdates G L := fun a he i => (h₀.letters.1 a he i).trans hp'
  have hz := route_low hg h₀.projected.le hZ
  rw [List.take_length] at hz
  have hpay := hc G H J C L s h U r E (R q) m hd' hl hv h₀.good hr hz ha
  have hK : d+1 ≤ K := Nat.succ_le_succ (hd.trans ((Nat.le_add_right n g).trans
    (elementary_ge ..)))
  exact ⟨p,q,⟨le_rfl,le_rfl,(Nat.add_le_add_left
    (Scan.width_mono d (Nat.le_add_left z K)) p).trans hq⟩,
    hpay.relax (selectionCost.mono (Nat.le_add_left ..) le_rfl hK (Nat.le_add_right ..))
      le_rfl⟩

end VASS.Ordinary.Raw.Terminal.Outer
