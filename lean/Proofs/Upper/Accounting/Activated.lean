import Statements.Activations
import Proofs.Upper.Linear.Levels
import Proofs.Upper.Accounting.Progress

/-! No activated site can be the small coordinate in the affine
alternative. Only an original exterior mark can have to be revoked. -/

namespace VASS.Scan

open Linear

theorem activated_directions : ActivatedDirections := by
  intro I J P C _ _ _ R W valid s p marks port A r q
    hs hr hstep ha hn hq hv hx hw B
  let D := {i | i ∈ marks ∨ (i ∈ W p ∧ i ∉ s.pending p)}
  have ht : B < R s.high := by
    have he := hs.1
    have := width_pos (Fintype.card I) s.count
    exact (hstep s.low).trans_le (hr.monotone (by omega))
  rcases level_alternative (R s.low) A r q (s.pending p : Set I) D ha hn hq with
    ⟨i,hi,he⟩ | h
  · rcases hi with hm | ⟨hi,hi'⟩
    · obtain ⟨c,hc⟩ := hv port hx
      exact .inl ⟨i,hm,he c port hc (fun j hj => hw j (hs.2.2.1 p hj))⟩
    · obtain ⟨x,hx,h₁,h₂⟩ := hs.2.2.2 p i hi hi'
      obtain ⟨c,hc⟩ := hv x hx
      exact False.elim (ht.not_ge (h₁.trans (he c x hc h₂)))
  · exact .inr h

end VASS.Scan
