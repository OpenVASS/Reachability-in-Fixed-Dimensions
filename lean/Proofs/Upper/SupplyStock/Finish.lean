import Proofs.Upper.SupplyStock.Combine

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {bs fs gs hs : List (Visit d P)} {l k j e f g : ℕ}
    {p₀ p₁ p₂ q₀ q₁ q₂ r₀ r₁ r₂ : List (Stock d)}

theorem finish (hv : Visits G A a b (bs++us)) (hv' : Visits G A a b es)
    (hw : Visits G A c e vs)
    (h : Changes R (bs++us) es r) (hs : Easy T B x es) (hp : Ledger.Paid T x (moves es))
    (ha : Advance Visit.letter Letter.generates T 0
      (x+(moves (bs++us++ds)).sum) vs us (pooled vs) r₁ r₂)
    (ht : Assigned Visit.letter Letter.generates ds t)
    (ht' : Ledger.Paid T (x+(moves es).sum+r₁.sum) t) (he : Preserves (r++moves ds) t) :
    Supplied G A T B a x bs us ds vs := by
  obtain ⟨fs,gs,j,rfl,hb,hf,hg,hf',hg'⟩ := align h.fixed hv hv'
  have hc : Coarsens (moves (fs++gs)) (moves fs ++ pooled gs) := by
    rw [moves_append]
    exact (Coarsens.refl _).append hg.coarsens.1
  have h₁ : Assigned Visit.letter Letter.generates gs (pooled gs) := hg.coarsens.2
  obtain ⟨m,hm,ha'⟩ := (same_letters hg' h₁).add ha.early
  have hl : fs.length = bs.length := by simpa using congrArg List.length hf'
  have ht₀ : List.Forall₂ (fun C D => C.first = D.first ∧ C.last = D.last ∧ C.letter = D.letter) bs fs := by
    have ht₀ := List.forall₂_take bs.length h.fixed
    rw [List.take_left,← hl,List.take_left] at ht₀
    exact ht₀
  refine ⟨fs,_,_,hf,hb,hl,hf',ht₀,hs.left,(ha'.append ht).append ha.late,?_⟩
  have ht'' := ht'
  rw [← hc.total] at ht''
  have hp' := h.transfer he
  rw [← moves_append] at hp'
  rw [moves_append (bs++us++ds)]
  exact combine (paid_coarsen hc hp) ha.supply ht''
    (hp'.trans (hc.preserves.append (.refl _))) ha.tail
    (hw.coarsens.1.preserves.trans ha.preserve) hm

end Retain
end VASS.Ordinary.Raw.Terminal
