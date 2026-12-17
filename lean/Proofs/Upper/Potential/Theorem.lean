import Proofs.Upper.Potential.Paths
import Proofs.Upper.Normals.Integral

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Journey

variable {d l r p q L M E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {H : Space d} {J : Finset (Fin d)} {A : Spine d l r} {c : ℕ → Row d}


namespace Offsets

theorem potential (h : Offsets G x c L) (he : cycleSpace G ≤ A.space) :
    A.Potential G c := by
  intro e ha
  rw [← Spine.agree]
  convert he (h.edges e ha) using 1
  funext i
  simp [liftRow]
  ring

theorem levels (h : Offsets G x c L) (he : cycleSpace G ≤ H) (hx : Level H E x.stock) :
    ∃ r, Levels G H r (E+L) ∧ liftMark x.stock - r x.pc ∈ H ∧
      ∀ u z, Run G x u z → liftMark z.stock - r z.pc ∈ H := by
  obtain ⟨b,hb,hx⟩ := hx
  let r := fun p => b + liftRow (c p)
  have hz : r x.pc = b := by
    funext i
    simp [r,h.zero,liftRow]
  rw [← hz] at hx
  have hl : Levels G H r (E+L) := by
    constructor
    · intro p i
      rw [Nat.cast_add]
      exact (abs_add_le _ _).trans (add_le_add (hb i) (lift_bound (h.norm p i)))
    · intro e ha
      unfold Transmit r
      convert he (h.edges e ha) using 1
      abel
  exact ⟨r,hl,hx,fun _ _ => hl.run hx⟩

end Offsets

theorem control_offsets : ControlOffsets := by
  intro d G x y w M hw hs hb
  obtain ⟨c,hc⟩ := Offsets.exists_offsets hw hs hb
  exact ⟨c,hc,fun _ => hc.potential,fun _ _ => hc.levels⟩

end VASS.Ordinary.Raw.Terminal
