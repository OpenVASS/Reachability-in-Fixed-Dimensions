import Proofs.Upper.Lineup.Pack

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered

noncomputable section

variable {d h l r c M N P R W S Q T D : ℕ}

namespace Lineup

variable {L : Lineup d h}

open scoped Classical

variable {B : Parts d h} {n : (i : Fin h) → Fin (L.len i) → Fin (L.width i) → ℝ}
  {z : (i : Fin h) → Fin (L.len i+1) → Stock d} {E : Fin h → ℝ}

theorem Packed.original (hl : L.Packed B c M R N W S Q T) (i : Fin h) (b : Bool) :
    (L.assemble B).original ∘ (L.assemble B).port i b = (L.panel i).stock b := by
  cases b
  · exact (hl.low i.castSucc).last.trans (hl.ready.left i)
  · exact (hl.low i.succ).first.trans (hl.ready.right i)

theorem Packed.local_data (h : L.Packed B c M R N W S Q T) : (L.assemble B).Local :=
  ⟨fun i => ⟨(h.high i).levels.defines,(h.high i).span⟩,fun i => (h.high i).levels.support,
    fun i => (h.high i).levels.columns,fun i => (h.high i).init⟩

theorem Packed.size (h : L.Packed B c M R N W S Q T) :
    (L.assemble B).Size (Panel.room M) R := by
  have hc := h.ready.dim
  have hl : 2^M ≤ 2^(Panel.room M) := Nat.pow_le_pow_right (by decide) Panel.input_le
  refine ⟨pos,hc.trans Panel.input_le,h.ready.count.trans Panel.input_le,fun j => ?_,fun i => ?_,
    fun i => (h.high i).vars,fun j k i => ((h.low j).coeff k i).trans hl,fun i j k =>
      ((h.high i).levels.small j k).trans (Panel.level_fits hc),fun i k a j => ?_,
    fun i => (h.high i).adds,fun i => (h.high i).fits,fun j k => ?_,fun i j => ?_⟩
  · have hm := Stretch.size hc (h.ready.lengths j)
    exact ⟨(h.low j).cols.trans hm,(h.low j).rows.trans hm⟩
  · exact ⟨(h.ready.high i).length.trans Panel.input_le,(h.ready.high i).width.trans Panel.input_le⟩
  · have hi := h.ready.high i
    apply ((h.high i).levels.size k a j).trans
    apply (Nat.mul_le_mul_right _ (hi.basis.le hi.valid)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) ((show M+M ≤ 3*M+1 by omega).trans Panel.ample)
  · exact ((h.low j).rhs k).trans (Nat.pow_le_pow_right (by decide) Stretch.bound)
  · rw [h.original,h.original]
    have he := (h.high i).levels.bounds _ _ _ _ _ (h.ready.high i).run j
    exact (he.trans (Panel.level_rhs hc)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

end Lineup
end
end VASS.Ordinary.Raw.Terminal
