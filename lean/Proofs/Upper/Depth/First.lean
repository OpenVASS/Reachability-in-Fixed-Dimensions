import Proofs.Upper.Depth.Track
import Proofs.Upper.Depth.Polynomial

/-! Stop at the first cut at or above the common threshold. Every
requested hit is still available in the suffix, possibly at its start. -/

namespace VASS.Ordinary.Depth

variable {d T : ℕ} {G : List (Arc d)} {S : Finset (Fin d)} {i : Fin d}
    {x y : Config d} {w : List (Arc d)} {a : Arc d}

theorem Hits.tail (h : Hits G x (a::w) i T) (hf : a.Fires x y) (hx : x.stock i < T) :
    Hits G y w i T := by
  obtain ⟨u,v,z,e,hu,hz⟩ := h
  cases u with
  | nil => cases hu;exact (hx.not_ge hz).elim
  | cons b u =>
    obtain ⟨rfl,he⟩ := List.cons.inj e
    cases hu with
    | cons _ hg hu =>
      obtain rfl := hf.unique hg
      exact ⟨u,v,z,he,hu,hz⟩

theorem Hits.lower {t : ℕ} (h : Hits G x w i T) (he : t ≤ T) : Hits G x w i t := by
  obtain ⟨u,v,z,e,hu,hz⟩ := h
  exact ⟨u,v,z,e,hu,he.trans hz⟩

theorem first (h : Run G x w y) (ne : S.Nonempty) (he : Separate G x w S T) :
    ∃ j ∈ S, ∃ u v z, w = u ++ v ∧ Trace (Step G S T) (view S x) u (view S z) ∧
      Run G z v y ∧ T ≤ z.stock j ∧ Separate G z v S T := by
  induction h with
  | nil =>
    obtain ⟨j,hj⟩ := ne
    obtain ⟨u,v,z,e,hu,hz⟩ := he j hj
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e.symm
    cases hu
    exact ⟨j,hj,[],[],_,rfl,.nil _,.nil _,hz,he⟩
  | @cons x y z a w ha hf hw ih =>
    by_cases h₀ : ∀ i ∈ S, x.stock i < T
    · have h₁ : Separate G y w S T := fun i hi => (he i hi).tail hf (h₀ i hi)
      obtain ⟨j,hj,u,v,t,e,hu,hv,ht,h₂⟩ := ih h₁
      exact ⟨j,hj,a::u,v,t,congrArg (List.cons a) e,.cons (step ha hf h₀) hu,hv,ht,h₂⟩
    · push Not at h₀
      obtain ⟨i,hi,hx⟩ := h₀
      exact ⟨i,hi,[],a::w,x,rfl,.nil _,.cons ha hf hw,hx,he⟩

end VASS.Ordinary.Depth
