import Statements.OuterLetters
import Proofs.Upper.Components.Inside
import Proofs.Upper.VisitRule.Floors
import Proofs.Upper.Return.Short

/-! Reversing a subgraph preserves the local size bound, including isolated visits. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {F Z : Journey d} {x y : Config d} {A : Middle d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}

def undo (Z : Journey d) : Journey d := ⟨back Z.graph,back Z.word,Z.finish,Z.start⟩

theorem undo_control {p : ℕ} (h : (undo Z).instanceOf.control p) : Z.instanceOf.control p := by
  rcases h with h | h | ⟨a,ha,he⟩
  · exact .inr (.inl h)
  · exact .inl h
  · have h' : a.reverse ∈ Z.graph := by
      simpa only [back_back] using back_mem (G := back Z.graph) ha
    exact .inr (.inr ⟨_,h',he.symm⟩)

theorem undo_slot (hz : Slot K Z) : Slot (back Z.graph) (undo Z) := by
  refine ⟨hz.run.reverse,?_,List.Subset.refl _,?_,fun _ h _ _ => h⟩
  · intro p q hp hq
    obtain ⟨w,hw⟩ := Instance.traffic hz.strong (undo_control hq) (undo_control hp)
    exact hw.reverse.transitive
  · have hinj : Function.Injective (Arc.reverse (d := d)) :=
      Function.LeftInverse.injective Arc.reverse_reverse
    exact List.Nodup.map_on (fun _ _ _ _ h => hinj h) (List.nodup_reverse.mpr hz.nodup)

theorem reverse_local (hl : LocalBound F P) (hs : K ⊆ back F.graph) (hz : Slot K Z) :
    Z.graph.length ≤ P := by
  have h := back_subset (hz.sub.trans hs)
  rw [back_back] at h
  have he := hl.2 _ h _ (undo_slot hz)
  simpa only [undo,back_length] using he

end VASS.Ordinary.Raw.Terminal.Outer
