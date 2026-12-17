import Proofs.Upper.Lineup.System

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered

noncomputable section

variable {d h l r c M N P R W S Q T D : ℕ}

namespace Lineup

variable {L : Lineup d h}

open scoped Classical

variable {B : Parts d h} {n : (i : Fin h) → Fin (L.len i) → Fin (L.width i) → ℝ}
  {z : (i : Fin h) → Fin (L.len i+1) → Stock d} {E : Fin h → ℝ}

variable (ha : L.Packed B c M R N W S Q T)
include ha

theorem Packed.port (i : Fin h) (b : Bool) :
    (L.assemble B).designated ∘ (L.assemble B).port i b =
      fun j => ((L.panel i).stock b j : ℝ) := by
  rw [Assembly.port_old]
  exact funext fun j => congrArg Nat.cast (congrFun (ha.original i b) j)

theorem Packed.endpoint (i : Fin h) (b : Bool) :
    (L.assemble B).endOld i b = (L.panel i).expected b := by
  rw [Assembly.endOld,ha.port,SideData.shifted]
  change _ + (B.side i b).shift (B.side i b).old = _
  rw [(ha.high i).shift]
  rfl

theorem Packed.design (hz : ∀ i, (L.panel i).Shadow (n i) (z i) (E i)) :
    (L.assemble B).Data n z E := by
  refine ⟨fun i => (hz i).error,fun i => (ha.high i).old,fun i => (hz i).counts,
    fun i => (hz i).stocks,?_,?_,?_,fun i => (hz i).balance⟩
  · intro i b j
    rw [ha.port]
    exact (ha.high i).tests _ (hz i).sides b j
  · intro i j
    rw [ha.endpoint]
    exact (hz i).start j
  · intro i j
    rw [ha.endpoint]
    exact (hz i).finish j

end Lineup
end
end VASS.Ordinary.Raw.Terminal
