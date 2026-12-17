import Proofs.Upper.ReleaseAccess.Miss

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d A B L M V N n m a b c p q r : ℕ} {G w u v t : List (Arc d)}
  {W : Finset (Fin d)} {x : Row d} {H : Space d} {i j k : Fin d}
variable {F U S : Finset (Fin d)} {D T K : ℕ} {y : Row d} {e : Arc d}
variable {P : Portion d} {ps : List (Portion d)}
variable {R : ℕ} {head tail : List (Portion d)}

theorem release_access : ReleaseAccess := by
  intro d G W U p q x w ps B D T hD hx hp
  refine ⟨?_,hp.residue D T,?_,fun i hi => hp.unchanged D T hi,
    fun _ _ _ he _ _ _ _ hi hn => hp.cut hD he hi hn⟩
  · intro S hs hh
    refine ⟨hp.walk D T,hs,?_,?_,?_⟩
    · intro i hi
      by_contra h
      exact (hp.unhit hD (hs hi) h).2 (hh i hi)
    · intro u v he i hi h
      by_contra! hn
      exact hn.not_ge (hp.nonnegative hD hx he hi (h.no_hit (hn.trans_le
        (Int.natCast_nonneg T))))
    · intro i hi hn
      rw [Pi.add_apply,hp.unchanged D T (hp.unhit hD hi hn).1]
  · intro i hi
    by_contra h
    obtain ⟨hi,hu⟩ := Finset.mem_sdiff.mp hi
    exact hu (hp.unhit hD hi h).1

end VASS.Ordinary.Raw.Terminal
