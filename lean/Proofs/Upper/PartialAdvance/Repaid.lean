import Statements.CreditRelay
import Proofs.Upper.PartialAdvance.Theorem
import Proofs.Upper.PartialAdvance.Relay

/-! One advance serves every old cut that meets the repayment test.
The choice of the future peak may depend on the cut and coordinate. -/

namespace VASS.Linear.Ledger

open Ordered Selection

variable {d n k : ℕ} {I X : Type} {f : X → I} {S : Finset I} {C : I → Stock d → Prop}
    {x y z b c v : Stock d} {D T R : Finset (Fin d)} {i : Fin d}
    {p q r s t u w m : List (Stock d)} {a a' : X} {cs ds es : List X}
variable {B K N : ℕ} {α β ε : ℝ} {ts vs us : List X}
    {p₁ p₂ q₁ q₂ r₁ r₂ t₁ t₂ : List (Stock d)}

variable {M E : ℕ}



theorem Advance.repaid {a : ℝ}
    (h : Advance f C T (α • lending T R x) x cs ds p r t)
    (hE : 2 ≤ E)
    (hg : ∀ u, u <+: p → ∀ i ∈ R,
      α * (x i + u.sum i) ≤ E * (E * r.sum i + α * mass R x))
    (hi : i ∈ T) (ha : Repaid T R E α x p i a) : a ≤ r.sum i := by
  rcases ha with ha|⟨hr,u,hu,ha⟩
  · have hs := h.supply.finish hi
    rw [Pi.add_apply] at hs
    linarith only [ha,hs]
  have he : (0 : ℝ) < E := by exact_mod_cast (show 0 < E by omega)
  exact le_of_mul_le_mul_left
    (le_of_add_le_add_right (le_of_mul_le_mul_left (ha.trans (hg u hu i hr)) he)) he

theorem credit_relay : CreditRelay := by
  obtain ⟨c,hc⟩ := partial_advance
  refine ⟨c,fun d n M => ?_⟩
  intro E
  obtain ⟨hE,ha⟩ := hc d n M
  refine ⟨hE,?_⟩
  intro X I f S C T R cs ds a x y z p q w m v α h b hr hm hn hs hd hv hp hα hα' he hq hw hy hz hl hc
  obtain ⟨r,t,ha,_,_,hg⟩ := ha f S C T R cs ds h v α hr hm hn hs hd hv hp hα hα'
  have hu : ∀ u, u <+: m → ∀ i ∈ T, z i - r.sum i ≤ (x+(p++w).sum) i + u.sum i := by
    intro u hu i hi
    exact sub_le_comm.mp (ha.repaid hE hg hi (hc u hu i hi))
  obtain ⟨w',hw',hh⟩ := loan_relay f C T cs ds a x b y z p q w m v r t he hq hw hy hz ha hl hu
  exact ⟨r,t,w',ha,hw',hh⟩

end VASS.Linear.Ledger
