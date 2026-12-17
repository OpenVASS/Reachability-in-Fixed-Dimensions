import Proofs.Upper.Approximate.Inventory

namespace VASS.Ordinary.Travel

variable {d p q V L A M B : ℕ} {G H w u v : List (Arc d)} {S F U : Finset (Fin d)}
    {x : Row d} {D : Lift d} {z y : Config d}
variable {C : Finset (Fin d)} {E n m : ℕ} {t g : List (Arc d)}

theorem Tracks.circuit (h : Tracks D G p w F x) (hv : BoundUpdates D.graph V)
    (he : Ends D x (endSize d L V M)) (hf : F ⊆ C)
    (ht : Block D.graph C (liftSize d L V M * pieceSize d L V M) t)
    (hc : D.graph ⊆ t) (hg : Block D.graph C (pieceSize d L V M) g) (E : ℕ) :
    ∃ u, Return D.graph F C x D.base u ∧ u.length ≤ returnSize d L V M E ∧
      u.Perm (copies g (multiplier d L V M E) ++
        copies t (rounds d L V M E * (2*endSize d L V M+1))) := by
  obtain ⟨P,Q,hp,hq,hl₁,hl₂,hP,hQ,hd⟩ := he
  let m := 2*endSize d L V M+1
  let N := repeats d L V M E
  let n := rounds d L V M E
  have hl : m*t.length + N*g.length ≤ roundSize d L V M E :=
    Nat.add_le_add (Nat.mul_le_mul_left _ ht.length) (Nat.mul_le_mul_left _ hg.length)
  have hs := h.live.trans hf
  obtain ⟨u,hu,hleg,_,hp⟩ := buffered_circuit D.graph D.base V D.live x P Q t g m N n
    h.rooted hv hp hq hP hQ hd ht.balanced hg.balanced ht.sub hc hg.sub
    (fun _ a => ht.zero _ (hs a)) (fun _ a => hg.zero _ (hs a)) (by unfold m;omega)
    ((Nat.mul_le_mul_left V hl).trans (Nat.le_succ _))
  have hz := (((ht.zero.copies m).append (hg.zero.copies N)).copies n).perm hp.symm
  refine ⟨u,⟨hu,?_,hz⟩,?_,exchange _ _ _ _ _ _ hp⟩
  · intro a b e i hi
    by_cases ha : i ∈ D.live
    · exact hleg a b e i ha
    · exact (h.guard u hu).1 a b e i (Finset.mem_sdiff.mpr ⟨hi,ha⟩)
  · rw [hp.length_eq,copies_length,List.length_append,copies_length,copies_length]
    exact Nat.mul_le_mul_left n hl

theorem Return.more (hw : Return G F C x p w) (hv : BoundUpdates G V)
    (hl : w.length ≤ B) (hh : ∀ i ∈ S, i ∈ F ∨ (V*B : ℕ) ≤ x i) : Return G S C x p w := by
  refine ⟨hw.trace,?_,hw.zero⟩
  have h : Legal (S \ F) x w := by
    refine Legal.by_length hw.trace.subset hv ?_
    intro i hi
    obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hi
    exact (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ hl)).trans ((hh _ hs).resolve_left hn)
  intro a b e i hi
  by_cases hm : i ∈ F
  · exact hw.legal a b e i hm
  · exact h a b e i (Finset.mem_sdiff.mpr ⟨hi,hm⟩)

theorem Tracks.project (h : Tracks D G p w F x) (hr : Return D.graph F C x D.base u) :
    Return G F C x p (u.map (relabel D.control)) := by
  refine ⟨?_,relabel_legal.mpr hr.legal,fun i hi => by rw [effect_relabel,hr.zero i hi]⟩
  rw [← h.root]
  exact hr.trace.map _ _ h.projects (fun _ => rfl) (fun _ => rfl)

end VASS.Ordinary.Travel
