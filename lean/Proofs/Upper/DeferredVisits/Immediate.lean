import Statements.DeferredVisits
import Proofs.Upper.PaidVisits.Cover
import Proofs.Upper.FreeSelection.Theorem

/-! Actual sites are the direct interpretation of a selection.
This recovers the single-scale request with its original bounds. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}
    {I : Entrances G A L} {V : SelectionRule G A T}
    {Q : Stock d → List (Visit d L) → Prop} {m : List (Stock d)}

def immediate (G : List (Arc d)) (A : Chunk d) (T : Finset (Fin d)) : SelectionRule G A T where
  answer x a b n M h m :=
    ∀ i j, i ≤ a → b ≤ j+1 → i ≤ j → Service G A T x i j M h (n*M) m
  direct h := h
  relax hM hh h i j hi hj hij :=
    (h i j hi hj hij).relax hM hh (Nat.mul_le_mul_left _ hM)
  append := by
    intro x a b c n l M h m t hab hbc hl hr i j ha hc hij
    let y := min b j
    have hu := hl i y ha (by unfold y;omega) (by unfold y;omega)
    have hv := hr y j (min_le_left ..) hc (min_le_right ..)
    rw [Nat.add_mul]
    exact hu.append hv
  transfer := by
    intro x a b n M h m t he _ ht i j hi hj hij
    obtain ⟨l,hl,hn,hp,hx⟩ := ht i j hi hj hij
    exact ⟨l,hl,hn,he.trans hp,hx⟩

theorem immediate_test (I : Entrances G A L) (T : Finset (Fin d)) (hc : VisitTest G A L μ) :
    SelectionTest (immediate G A T) I μ := by
  refine ⟨hc.increasing,hc.cap,hc.positive,?_⟩
  intro B h a l x cs hv hl hn hf _ hp
  have ha := hv.nonnil hn
  have hs := hv.source ha
  rw [Nat.add_sub_cancel] at hs
  obtain ⟨t,ht,hl',he⟩ := hc.failed B l hl hf a l h (by omega) le_rfl _ hs
  intro u v hu hv _
  exact ⟨t,ht.sub hu (by omega),hl'.trans (Nat.le_mul_of_pos_left _
    (List.length_pos_of_ne_nil hn)),he.preserves,paid_coarsen he hp⟩

def unrestricted (G : List (Arc d)) (A : Chunk d) (L : ℕ) : Entrances G A L :=
  ⟨fun _ => True,fun _ _ _ _ => trivial⟩

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
