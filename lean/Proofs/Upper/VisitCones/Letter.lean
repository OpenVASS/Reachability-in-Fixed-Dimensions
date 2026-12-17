import Statements.VisitCones
import Proofs.Upper.SelectionWord.Exit
import Proofs.Upper.SplitVisit.Inside

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}


namespace Letter

/-- The finite words may use components of a much larger graph. Every circuit
from an internal control is nevertheless a circuit of the indicated visit. -/
theorem inside (hj : Slot G J) (hp : J.instanceOf.control p) (hw : Walk G p w p) :
    Walk J.graph p w p := by
  have hm : SameComponent G J.start.pc p :=
    ⟨hj.travel (.inl rfl) hp,hj.travel hp (.inl rfl)⟩
  apply (Slot.inside_walk hw hm hm).mono
  intro a ha
  obtain ⟨h,h₁,h₂⟩ := Slot.inside_mem.mp ha
  exact hj.full _ h h₁ h₂

theorem encode (hv : BoundUpdates J.graph L) (hb : Block J.graph W (blockSize d L L) w) :
    row (L := L) (Tally.encode (columnBound d L) (effect w)) = effect w := by
  funext i
  exact Tally.value_encode ((effect_bound hb.sub i L (fun a ha => hv a ha i)).trans
    (Nat.mul_le_mul_right L hb.length))

theorem exists_letter (hj : Slot G J) (hl : J.graph.length ≤ L) (hv : BoundUpdates J.graph L)
    (W : Finset (Fin d)) : ∃ C : Letter d L, C.represents G J W := by
  classical
  let C : Letter d L := Finset.univ.filter fun a =>
    ∃ w, Block J.graph W (blockSize d L L) w ∧ effect w = row (L := L) a
  have hc (v) : C.generates v ↔ ∃ w, Block J.graph W (blockSize d L L) w ∧
      liftRow (effect w) = v := by
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨w,hw,he⟩ := (Finset.mem_filter.mp ha).2
      exact ⟨w,hw,congrArg liftRow he⟩
    rintro ⟨w,hw,rfl⟩
    have he := encode hv hw
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,he.symm⟩,congrArg liftRow he⟩
  refine ⟨C,hc,fun p hp α v => ⟨fun ho => Conic.trans ho ?_,fun ht => Conic.mono ht ?_⟩⟩
  · rintro _ ⟨w,hw,rfl⟩
    obtain ⟨bs,hb,hs⟩ := (small_circulations _ _ _ _ _ _ hl hv
      (inside hj hp hw.trace) hw.zero).1
    rw [effect_perm hb]
    exact Pool.flatten bs fun b h => (hc _).mpr ⟨b,hs b h,rfl⟩
  · intro u hu
    obtain ⟨w,hw,rfl⟩ := (hc _).mp hu
    exact WordCut.control_backed hp α hj hl hw

end Letter

end VASS.Ordinary.Raw.Terminal
