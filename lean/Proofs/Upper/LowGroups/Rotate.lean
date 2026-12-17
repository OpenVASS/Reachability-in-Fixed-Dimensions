import Statements.LowGroups
import Proofs.Upper.Entrance.Cut
import Proofs.Upper.Playback.Round
import Proofs.Upper.Approximate.Circuit
import Proofs.Upper.WeakBlocks.Theorem

namespace VASS.Ordinary.Travel

variable {d p L H B n q r k T : ℕ} {G u v w t z y : List (Arc d)}
  {S : Finset (Fin d)} {x : Row d} {D : Lift d} {J : Type}

theorem Return.rotate (h : Return G S S x p (u ++ v)) :
    ∃ c, Return G S S (x + effect u) c (v ++ u) ∧
      ∀ z, Return G S S (x + effect u) c z → ∀ q, 1 ≤ q →
        ∃ y, Return G S S x p y ∧ y.Perm (copies (u ++ v) q ++ z) := by
  obtain ⟨c,hu,hv⟩ := h.trace.cut
  obtain ⟨ha,hb⟩ := legal_cut h.legal
  have hz := h.zero
  refine ⟨c,⟨hv.append hu,hb.append (ha.increase ?_),hz.perm List.perm_append_comm⟩,?_⟩
  · intro i hi
    have e := hz i hi
    rw [effect_append] at e
    simp only [Pi.add_apply]
    omega
  intro z g q hq
  obtain _|q := q
  · omega
  have ins : Return G S S x p (u ++ (z ++ v)) := by
    refine ⟨hu.append (g.trace.append hv), ha.append (g.legal.append (hb.increase ?_)),?_⟩
    · intro i hi
      simp [g.zero i hi]
    · intro i hi
      rw [effect_append,effect_append,g.zero i hi,zero_add,← effect_append,hz i hi]
  refine ⟨_,(h.iterate q).join ins,?_⟩
  rw [copies_add]
  simp only [copies_succ,copies_zero,List.append_nil,List.append_assoc]
  exact (List.perm_append_comm.append_left u).append_left _

end VASS.Ordinary.Travel
