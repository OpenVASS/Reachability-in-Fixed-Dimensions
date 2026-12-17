import Proofs.Upper.LowGroups.Rotate

namespace VASS.Ordinary.Travel

variable {d p L H B n q r k T : ℕ} {G u v w t z y : List (Arc d)}
  {S : Finset (Fin d)} {x : Row d} {D : Lift d} {J : Type}

open Pricing

theorem Tracks.fill (h : Tracks D G p w S x) (hv : BoundUpdates D.graph L)
    (he : Ends D x (endSize d L L H)) (ht : Block D.graph S T t) (hc : D.graph ⊆ t)
    (hg : Block D.graph S T z) (r : ℕ) :
    let k := buffer d L H T r
    ∃ y, Return D.graph S S x D.base y ∧ y.Perm (copies t k ++ copies z (k*r)) := by
  obtain ⟨P,Q,hp,hq,h₁,h₂,hP,hQ,hd⟩ := he
  let m := 2*endSize d L L H + 1
  let n := L * (m*T + m*r*T) + 1
  have hn : L * (m*t.length + m*r*z.length) ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ ht.length)
      (Nat.mul_le_mul_left _ hg.length))).trans (Nat.le_succ _)
  obtain ⟨y,hy,hl,_,hu⟩ := buffered_circuit D.graph D.base L D.live x P Q t z m (m*r) n
    h.rooted hv hp hq hP hQ hd ht.balanced hg.balanced ht.sub hc hg.sub
    (fun _ e => ht.zero _ (h.live e)) (fun _ e => hg.zero _ (h.live e)) (by unfold m;omega) hn
  have hz := (((ht.zero.copies m).append (hg.zero.copies (m*r))).copies n).perm hu.symm
  refine ⟨y,⟨hy,?_,hz⟩,?_⟩
  · intro a b e i hi
    by_cases ha : i ∈ D.live
    · exact hl a b e i ha
    · exact (h.guard y hy).1 a b e i (Finset.mem_sdiff.mpr ⟨hi,ha⟩)
  · have eq := exchange _ _ _ _ _ _ hu
    rw [← Nat.mul_assoc] at eq
    exact eq.trans List.perm_append_comm

theorem Tracks.repeated (h : Tracks D G p w S x) (hz : Restores S w)
    (hq : 1 ≤ q) :
    Block D.graph S (q*w.length) (copies D.word q) ∧ D.graph ⊆ copies D.word q := by
  have hw : Restores S D.word := by
    rw [← h.word] at hz
    exact fun i hi => by rw [← effect_relabel D.control];exact hz i hi
  have hb : Block D.graph S w.length D.word :=
    ⟨h.trace.subset,h.trace.balanced,by rw [← h.word,List.length_map],hw⟩
  refine ⟨hb.copies q,?_⟩
  obtain _|q := q
  · omega
  rw [copies_succ]
  exact fun _ e => List.mem_append_left _ (h.support e)

end VASS.Ordinary.Travel
