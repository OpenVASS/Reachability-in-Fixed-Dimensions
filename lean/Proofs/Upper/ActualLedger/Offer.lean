import Proofs.Upper.ActualLedger.List

/-! Derive the ordered private movements and the stock error from the actual run. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {v : Stock d}

theorem record_stock {f : Fin C.word.length → Stock d} (hs : StackStock G H C f E) :
    ActualLedger G H C E (List.ofFn f) := by
  constructor
  · have h : OfferedList G C 0 (0+C.word.length) (List.ofFn f) := by
      apply offered_positions
      intro i
      obtain ⟨y,w,hy,hw,he⟩ := hs.options i
      rw [Nat.zero_add]
      exact ⟨y,hy,Conic.single (P := OptionAt G C.waiting y.pc (marking y)) ⟨w,hw,he⟩⟩
    simpa using h
  · intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    obtain ⟨_,w,_,_,he⟩ := hs.options k
    exact ⟨effect w,he⟩
  · intro z hz
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hz
    exact hs.silent k
  · intro b i
    rw [prefix_sum]
    exact hs.error b i
  · rw [List.sum_ofFn]
    exact hs.total
  · intro D
    exact of_paid _ (hs.paid D (fun i => (C.start.stock i : ℝ)) (fun _ _ => le_rfl))

theorem actual_ledger : ∃ e, ∀ {d : ℕ} (G : List (Arc d)) (H : Space d) (C : Chunk d)
    (s h U L : ℕ), d ≤ L → G.length ≤ L → BoundUpdates G L → cycleSpace G ≤ H →
    C.Good G s h U → ∃ m, ActualLedger G H C (elementary e (L+U)) m := by
  obtain ⟨e,he⟩ := fresh_stock
  refine ⟨e,?_⟩
  intro d G H C s h U L hd hl hv hg hc
  have h₀ : CoversClosed G H := fun _ _ h => hg (closed_space h)
  obtain ⟨f,hf⟩ := he G H C s h U L hd hl hv h₀ hc
  exact ⟨_,record_stock hf⟩

end VASS.Ordinary.Raw.Terminal.Outer
