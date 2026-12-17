import Proofs.Upper.Carrier.Guard

namespace VASS.Ordinary.Raw.Carrier

open Rounding
variable {d k p q M N B a b L : ℕ} {G T W w u v c : List (Arc d)}
    {i j : Fin d} {I : Type} [Fintype I] {C : I → List (Arc d)} {n : I → ℕ}
    {f : Bool}

theorem insert (ht : Tour G p w) (hs : Safe f i w M)
    (hc : SimpleCycle G c) (hv : BoundUpdates G k) (he : Good f (effect c i))
    (a : ℕ) : ∃ r, Tour G p r ∧ Safe f i r (M+c.length*k) ∧
      r.length = w.length + a*c.length ∧
      ∀ j, effect r j = effect w j + a*effect c j := by
  obtain ⟨⟨s,hc'⟩,hne,_⟩ := hc
  cases c with
  | nil => contradiction
  | cons x c =>
    have ha := hc'.subset List.mem_cons_self
    obtain ⟨u,v,rfl,hu,hv'⟩ := ht.1.at_source (ht.2 ha)
    have e := (Walk.cons_iff.mp hc').1
    subst s
    obtain ⟨hh,hg⟩ := safe_copies hc'.subset hv he a
    refine ⟨_,⟨hu.append ((hc'.copies a).append (.cons ha hv')),?_⟩,hs.splice hh hg,?_,?_⟩
    · intro y hy
      rcases List.mem_append.mp (ht.2 hy) with hh|hh
      · exact List.mem_append_left _ hh
      exact List.mem_append_right _ (List.mem_append_right _ hh)
    · rw [List.length_append,List.length_append,copies_length,List.length_append]
      omega
    · intro j
      rw [effect_append,effect_append,effect_copies,effect_append]
      omega

omit [Fintype I] in
theorem many (ht : Tour G p T) (hv : BoundUpdates G k)
    (hc : ∀ t, SimpleCycle G (C t)) (n : I → ℕ) (S : Finset I)
    (he : ∀ t ∈ S, Good f (effect (C t) i)) :
    ∃ w, Tour G p w ∧ Safe f i w ((T.length + ∑ t ∈ S, (C t).length)*k) ∧
      w.length = T.length + ∑ t ∈ S, n t * (C t).length ∧
      ∀ j, effect w j = effect T j + ∑ t ∈ S, (n t : ℤ) * effect (C t) j := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨T,ht,by simpa using safe_short (f := f) (i := i) ht.1.subset hv,by simp,by simp⟩
  | @insert t S ht' ih =>
    obtain ⟨w,hw,hs,hl,hg⟩ := ih fun _ hu => he _ (Finset.mem_insert_of_mem hu)
    obtain ⟨v,hv',hh,hv'',he'⟩ := insert hw hs (hc t) hv (he t (Finset.mem_insert_self ..)) (n t)
    refine ⟨v,hv',?_,?_,fun j => ?_⟩
    · rw [Finset.sum_insert ht',add_comm (C t).length,← add_assoc,add_mul]
      exact hh
    · rw [hv'',hl,Finset.sum_insert ht'];omega
    · rw [he',hg,Finset.sum_insert ht'];omega

end VASS.Ordinary.Raw.Carrier
