import Proofs.Upper.OuterLetters.Back
import Proofs.Upper.VisitCones.Theorem

/-! The same alphabet bound works on each orientation and on every subgraph. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}

theorem alphabet_of_size (hb : BoundUpdates G P)
    (hs : ∀ K, K ⊆ G → ∀ Z, Slot K Z → Z.graph.length ≤ P) : Alphabet G P := by
  obtain ⟨_,h⟩ := visit_cones
  refine ⟨hb,?_⟩
  intro K hk Z hz
  have hn := hs K hk Z hz
  exact ⟨hn,fun W => (h d P).2.2 K Z W hz hn
    (fun _ he => hb _ (hk (hz.sub he)))⟩

theorem letters (hl : LocalBound F P) :
    Alphabet F.graph P ∧ Alphabet (back F.graph) P :=
  ⟨alphabet_of_size hl.1 hl.2,alphabet_of_size (reverse_update hl.1)
    (fun _ hs _ hz => reverse_local hl hs hz)⟩

theorem letters_bound : ∃ c, ∀ d P,
    Fintype.card (Letter d P) + P + visitCap d P P ≤ elementary c (d+P) := by
  obtain ⟨c,hc⟩ := visit_cones
  exact ⟨c,fun d P => (hc d P).2.1⟩

end VASS.Ordinary.Raw.Terminal.Outer
