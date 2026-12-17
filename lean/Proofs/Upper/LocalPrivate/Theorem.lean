import Proofs.Upper.LocalPrivate.Sites
import Proofs.Upper.FreeSelection.Cost
import Proofs.Upper.RetainStock.Pay

/-! A single failed coordinate suffices if its store lowers every high
component. With no high component the whole word admits coarsening,
including all tested stocks and all physical variations. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W F J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}

theorem local_visit_test : LocalVisitTest := by
  obtain ⟨a,ha⟩ := local_failed
  obtain ⟨b,hb⟩ := visit_cones
  let c := a+b+1
  refine ⟨c,?_⟩
  intro d G A L P s r hd hp hl hv hw hs hr hk
  refine ⟨fun _ _ he => selectionCost.mono le_rfl le_rfl le_rfl
    (Nat.add_le_add_left he _),?_,?_,?_⟩
  · intro B
    have h := (hb d P).2.1
    have h' : P + visitCap d P P ≤ elementary b (d+P) :=
      (Nat.add_le_add_right (Nat.le_add_left ..) _).trans h
    exact h'.trans ((selectionCost.pad hr le_rfl (le_refl b)).trans
      ((selectionCost.doubled hr (by omega : d+P ≤ (L+s+B)+(L+s+B))).trans
        (selectionCost.mono (by unfold c;omega) le_rfl (Nat.succ_pos d) le_rfl)))
  · intro B
    exact (show 1 ≤ L+s+B+c by unfold c; omega).trans (selectionCost.ge ..)
  intro B k hle hf l u T h₁ h₂ m hm
  unfold AllRaised at hf
  push Not at hf
  obtain ⟨i,hW,hF⟩ := hf
  have hR : LocalProjection G A.waiting
      (Unraised G A.waiting A.start.pc (marking A.start) B (A.word.take k)) r :=
    (hk i hW).weaken (Finset.singleton_subset_iff.mpr (Unraised.mem.mpr ⟨hW,hF⟩))
  obtain ⟨t,ht,hn,hc⟩ := ha G A L s B r T k hd hl
    (fun _ h i => (hv _ h i).trans hp) hw hs hr hle
    ⟨G,RouteSupport.all (CutStock.state hw k).choose_spec.subset,hR⟩ l u h₁ h₂ m hm
  have hc' : selectionCost a r (d+1) (L+s+B) ≤ selectionCost c r (d+1) (L+s+B) :=
    selectionCost.mono (by unfold c;omega) le_rfl le_rfl le_rfl
  exact ⟨t,ht.relax hc' le_rfl,hn.trans hc',hc⟩

theorem route_paid :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L s r T : ℕ) (m : List (Stock d)),
      d ≤ L → G.length ≤ L → BoundUpdates G L →
      Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) → 2 ≤ r →
      (∃ K, RouteSupport G A.start.pc A.word K ∧
        ∀ Z, Slot K Z → rankOn (cycleSpace Z.graph) A.waiting ≤ r) →
      OfferedList G A 0 A.word.length m →
      let M := selectionCost c r (d+1) (L+s)
      ∃ t, AtPeaks G A M T 0 A.word.length t ∧ t.length ≤ M ∧
        Ledger.Preserves m (t.map Site.move) ∧
        ∀ D x, Ledger.Paid D x m → Ledger.Paid D x (t.map Site.move) := by
  obtain ⟨c,hc⟩ := local_failed
  refine ⟨c,?_⟩
  intro d G A L s r T m hd hl hv hw hs hr hp hm M
  obtain ⟨K,hK,hp⟩ := hp
  obtain ⟨t,h₁,h₂,h₃⟩ := hc G A L s 0 r T A.word.length hd hl hv hw hs hr le_rfl
    ⟨K,by simpa using hK,fun Z hZ => (hp Z hZ).trans (Nat.le_add_right ..)⟩ _ _ (Nat.zero_le _) le_rfl m hm
  exact ⟨t,h₁,h₂,h₃.preserves,fun _ _ h => Retain.paid_coarsen h₃ h⟩

theorem local_paid :
    ∃ c, ∀ {d : ℕ} (G : List (Arc d)) (A : Chunk d) (L s r T : ℕ) (m : List (Stock d)),
      d ≤ L → G.length ≤ L → BoundUpdates G L →
      Run G A.start A.word A.finish → (∀ i ∈ A.waiting, A.start.stock i ≤ s) → 2 ≤ r →
      (∀ Z, Slot G Z → rankOn (cycleSpace Z.graph) A.waiting ≤ r) →
      OfferedList G A 0 A.word.length m →
      let M := selectionCost c r (d+1) (L+s)
      ∃ t, AtPeaks G A M T 0 A.word.length t ∧ t.length ≤ M ∧
        Ledger.Preserves m (t.map Site.move) ∧
        ∀ D x, Ledger.Paid D x m → Ledger.Paid D x (t.map Site.move) := by
  obtain ⟨c,hc⟩ := route_paid
  refine ⟨c,?_⟩
  intro d G A L s r T m hd hl hv hw hs hr hp hm
  exact hc G A L s r T m hd hl hv hw hs hr ⟨G,RouteSupport.all hw.subset,hp⟩ hm

end VASS.Ordinary.Raw.Terminal
