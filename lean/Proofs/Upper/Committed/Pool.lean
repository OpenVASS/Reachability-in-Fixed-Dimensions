import Proofs.Upper.Committed.Size

namespace VASS.Ordinary.Travel

open Linear Linear.Ordered

variable {d n p q K E L M B V T N : ℕ} {G w b : List (Arc d)}
  {W F : Finset (Fin d)} {x : Row d} {v : Stock d} {P : Pool d n}

theorem committed_pool : CommittedPool := by
  intro d G W F p x v L M E hv hf h K U
  obtain ⟨n,hn,c,a,hc,ha,he⟩ := few_terms _ _ h
  unfold Backed at hc
  choose b hb hf' hs using hc
  choose w r hw hp hr using fun i => hs i K
  have hl (i) : (w i).length ≤ U := by
    rw [(hp i).length_eq,List.length_append,copies_length]
    exact (Nat.add_le_add (Nat.mul_le_mul_left K (hb i).length) (hr i)).trans
      (Committed.length ..)
  have sub (i) : r i ⊆ G := List.append_subset.mp
    ((hp i).symm.subset.trans (hw i).trace.subset) |>.2
  have hz (i) : Restores F (b i) := fun j hj => (hb i).zero _ (hf hj)
  have hB (i) : (b i).length ≤ pieceSize d L L M :=
    (hb i).length.trans (Committed.piece_lower ..)
  have hu (i) : (b i).length ≤ U := (hB i).trans (Nat.le_add_right ..)
  refine ⟨n,by simpa [Stock,Module.finrank_pi] using hn,⟨fun i => effect (b i),w⟩,
    ⟨a,ha,?_⟩,⟨?_,hz,?_,fun i => Pool.clip (hw i) hv (hl i),hl,?_⟩,?_⟩
  · exact Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (fun v => a i • v) (hf' i)) he
  · intro i j
    exact (effect_bound (hb i).sub j L (fun _ h => hv _ h j)).trans
      (Nat.mul_le_mul_right _ (hB i))
  · exact fun i => ⟨b i,{hb i with length := hu i,zero := hz i},rfl⟩
  · exact fun i => Pool.excess (hp i)
      ((Nat.mul_le_mul_left E (hr i)).trans (Committed.excess ..)) (sub i) hv
  · exact fun i => ⟨b i,{hb i with length := hu i},rfl⟩

end VASS.Ordinary.Travel
