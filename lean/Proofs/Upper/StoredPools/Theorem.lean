import Proofs.Upper.StoredPools.Access
import Proofs.Upper.RecoverBlocks.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d L V R B A n p q r : ℕ} {G H b w u t : List (Arc d)}
    {W F : Finset (Fin d)} {J : Journey d} {x y z : Config d} {i : Fin d}
    {f : ℕ → ℕ} {v : Stock d} {bs : List (List (Arc d))}

theorem stored_pools : StoredPools := by
  intro d G W F f J L V R h hv hm p x B
  have hf := h.updates hv
  obtain ⟨w,bs,hp,hl,hb⟩ := recover_blocks _ _ _ _ _ _ _ _ h.length hf h.run.walk hm
  refine ⟨fun _ ht => h.backed ht,liftRow (effect bs.flatten),?_,?_⟩
  · exact Pool.flatten (A := Backed G W F p x B) bs (fun _ ht => h.backed (hb _ ht))
  intro i
  have hw : w ⊆ J.graph :=
    (List.append_subset.mp hp.symm.subset).1.trans h.run.walk.subset
  have hu := (effect_bound hw i V (fun _ h => hf _ h i)).trans (Nat.mul_le_mul_right _ hl)
  have he : |effect w i| ≤ (residual d L V R * V : ℕ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hu
  rw [effect_perm hp,effect_append,liftRow,Int.cast_add,add_sub_cancel_right]
  exact_mod_cast he

end VASS.Ordinary.Raw.Terminal
