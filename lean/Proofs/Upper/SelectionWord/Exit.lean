import Statements.SelectionWord
import Proofs.Upper.SelectionVisits.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G K w u v : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {J : Journey d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}

namespace WordCut

theorem control_backed (hp : J.instanceOf.control p) (α : Row d) (hj : Slot G J) (hl : J.graph.length ≤ L)
    (hb : Block J.graph W (blockSize d L V) w) :
    Backed J.graph W ∅ p α (visitCap d L V)
      (liftRow (effect w)) := by
  refine ⟨w,hb.mono (Nat.le_add_right ..),rfl,fun n => ?_⟩
  obtain ⟨t,ht,hc,hr⟩ := Tour.through hj.strong hp
    J.graph (List.Subset.refl _)
  have hs := List.append_subset.mpr ⟨copies_subset hb.sub n,ht.subset⟩
  obtain ⟨u,hu,hp⟩ := euler_circuit _ _ _ (rooted ht hc) hs
    (fun _ ha => List.mem_append_right _ (hc ha)) ((hb.balanced.copies n).append ht.balanced)
  refine ⟨u,t,⟨hu,by simp [Legal],by simp [Restores]⟩,hp,?_⟩
  exact (hr.trans (Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _))).trans
    (Nat.le_add_left ..)

theorem exit_backed (hj : Slot G J) (hl : J.graph.length ≤ L)
    (hb : Block J.graph W (blockSize d L V) w) :
    Backed J.graph W ∅ J.finish.pc (marking J.finish) (visitCap d L V)
      (liftRow (effect w)) :=
  control_backed (.inr (.inl rfl)) _ hj hl hb

theorem exit_pool (hj : Slot G J) (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hx : L ≤ N) (hu : Travel.Below W (marking J.start) J.word U) :
    ∃ Y : Site d, Y.Ready (L + visitCap d N L) ∧ Y.graph ⊆ G ∧ Y.test = W ∧
      Y.pc = J.finish.pc ∧ Matched J.word (residual d N L U * L) [Y] := by
  have hL := hj.length_le.trans hl
  have hf : BoundUpdates J.graph L := fun a ha => hv _ (hj.sub ha)
  obtain ⟨w,bs,hp,hw,hb⟩ := recover_blocks _ _ _ _ _ _ _ _ (hL.trans hx) hf hj.run.walk
    (Placement.limit hu hj.run)
  let v := liftRow (effect bs.flatten)
  have hc : Committed J.graph W ∅ J.finish.pc (marking J.finish) (visitCap d N L) v :=
    Pool.flatten (A := Backed J.graph W ∅ J.finish.pc (marking J.finish) (visitCap d N L)) bs
      (fun _ h => exit_backed hj (hL.trans hx) (hb _ h))
  let Y : Site d := ⟨J.graph,W,J.finish.pc,marking J.finish,v,∅⟩
  have hy : Y.Ready (L + visitCap d N L) :=
    ⟨hL.trans (Nat.le_add_right ..),fun _ ha i => (hf _ ha i).trans (Nat.le_add_right ..),
      fun _ _ => Int.natCast_nonneg _,.inr ⟨Finset.empty_subset _,hc.enlarge (Nat.le_add_left ..)⟩⟩
  refine ⟨Y,hy,hj.sub,rfl,rfl,Matched.tiny (by simp) ?_⟩
  intro i
  have hs : w ⊆ J.graph :=
    (List.append_subset.mp hp.symm.subset).1.trans hj.run.walk.subset
  have h₁ := (effect_bound hs i L (fun _ h => hf _ h i)).trans (Nat.mul_le_mul_right _ hw)
  have he : |effect w i| ≤ (residual d N L U * L : ℕ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h₁
  simp only [Y,billSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [effect_perm hp,effect_append]; unfold v; rw [liftRow,Int.cast_add,add_sub_cancel_right]
  exact_mod_cast he

end WordCut
end VASS.Ordinary.Raw.Terminal
