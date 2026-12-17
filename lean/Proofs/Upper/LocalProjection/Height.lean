import Statements.LocalProjection
import Proofs.Upper.SelectionVisits.Project
import Proofs.Upper.Components.Prefix

/-! The space used by a stream may depend on the current control.
All returns at that control lie in a single component. -/

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L M V N B p q r k n m s h U X Y c : ℕ} {G K w u v : List (Arc d)}
    {W J D : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {f : ℕ → ℕ}

namespace Heights

theorem Readings.local_stream {t : ℕ → Config d} (ht : Readings G W p q α w t)
    (hv : BoundUpdates G V) (hc : ¬StrictCover G W p w) :
    Stream (fun i => (cycleSpace (Slot.inside G i)).map (mask W)) t V w.length := by
  have hs := ht.stream hv hc
  refine ⟨hs.step,?_,hs.free⟩
  intro a b hab _ hp
  obtain ⟨v,_,hw,he⟩ := ht.interval hab.le hp
  have h := Slot.inside_walk hw (.self ..) (.self ..)
  refine ⟨_,closed_space h,?_⟩
  ext i
  by_cases hi : i ∈ W
  · rw [mask_apply,if_pos hi,Pi.sub_apply,liftRow,liftMark,liftMark,eq_sub_iff_add_eq,
      add_comm]
    exact_mod_cast (he i hi).symm
  simp [mask_apply,hi,liftMark,ht.zero _ _ hi]

theorem local_height (h : PaidRank c r)
    (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (hd : d ≤ X) (hL : L+1 ≤ X) (hV : V ≤ X) (hM : L*V ≤ X) (hx : c+5 ≤ X)
    (hw : Walk G p w q) (he : Legal W α w) (ha : ∀ i ∈ W, α i ≤ X)
    (hc : ¬StrictCover G W p w) (hR : ∀ i, rankOn (cycleSpace (Slot.inside G i)) W ≤ r) :
    Travel.Below W α w ((F r)^[c] X) := by
  obtain ⟨t,ht⟩ := readings hw he
  have hm (i : ℕ) : SmallSpace ((cycleSpace (Slot.inside G i)).map (mask W)) (L*V) := by
    have hslot := Slot.atPoint_slot G ⟨i,0⟩
    exact projected (hslot.length_le.trans hl) (fun a hg => hv a (hslot.sub hg)) W
  exact ht.travel (h hR hm (ht.local_stream hv hc) hd hM hV
    ((ht.number hl).trans hL) hx (ht.initial ha))

end Heights

end VASS.Ordinary.Raw.Terminal
