import Proofs.Upper.SplitRequest.Sections
import Proofs.Upper.SplitRequest.Theorem

/-! The same uniform constant works for every division of the old
word into an initial list and two receiving sections. -/

namespace VASS.Ordinary.Raw.Terminal.Retain

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

variable {d n P a b K E L k : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R : Finset (Fin d)} {x y z : Stock d} {p q r t f g : List (Stock d)}
    {C : Visit d P} {cs ds es us vs : List (Visit d P)} {α : ℝ}

theorem section_request : SectionRequest := by
  obtain ⟨c,hc⟩ := split_request
  refine ⟨c,?_⟩
  intro d P n a b j k K G A T R x cs vs es α E hk hr hR hu hv he hn hp ha hl hx hy
  obtain ⟨ds,p,q,r,h⟩ := hc G A T R x (cs++vs++es) α hk hr hR
    ((hu.append hv).append he) hn hp ha hl hx hy
  obtain ⟨us,f,g,t,m,hs⟩ := h.sections hu hv he
  exact ⟨us,f,g,t,m,r,hs⟩

end VASS.Ordinary.Raw.Terminal.Retain
