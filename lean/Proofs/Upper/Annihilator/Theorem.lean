import Proofs.Upper.Annihilator.Readings

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Finset

variable {d l r D L M S p q : ℕ} {G w : List (Arc d)}
  {J : Finset (Fin d)} {A : Spine d l r} {c : ℕ → Row d}
  {x y u v : Stocking d} {s t : List (Stage d)} {F : Fin d → Row d}

theorem annihilator : Annihilator := by
  intro d l r A G J c D M L ha hp hc
  obtain ⟨F,hF,hf⟩ := ha.equations
  refine ⟨F,hf,hF,ha.supported,hp.covers,hp.reverse.covers,A.member,
    ha.weight,A.agree,fun _ _ _ _ _ => hp.bound hf hF hc,?_⟩
  intro p q x y w u v s t h hfloor hr hu hx hy hl
  exact ⟨hfloor.change hc hu,hl.transport hf hp h,hr.move hx hy⟩

end VASS.Ordinary.Raw.Terminal
