import Proofs.Upper.FaceCut.Scale
import Proofs.Upper.StockService.Targets
import Proofs.Upper.RetainStock.Pay

/-! Every cut of a coarsening is an old cut. Both stock bounds are
therefore inherited, and variation can only decrease. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem pass_bounds (h : Coarsens p q) (hf : Ledger.Floor T x p A)
    (ht : Ledger.travel T p ≤ M*A) (hc : ∀ u, u <+: p → mass T (x+u.sum) ≤ α) :
    Ledger.Floor T x q A ∧ Ledger.travel T q ≤ M*A ∧
      ∀ u, u <+: q → mass T (x+u.sum) ≤ α := by
  refine ⟨?_,(mass_le (fun i _ => h.preserves.2 i)).trans ht,?_⟩
  · intro u hu
    obtain ⟨v,hv,he⟩ := h.cut hu
    rw [he]
    exact hf v hv
  intro u hu
  obtain ⟨v,hv,he⟩ := h.cut hu
  rw [he]
  exact hc v hv

theorem visits_space (hg : cycleSpace G ≤ H) (hv : Visits G C a b cs) :
    ∀ z ∈ moves cs, z ∈ silentSpace H C.waiting := by
  by_cases hh : cs = []
  · subst cs
    simp
  exact silent_offers hg (hv.source (hv.nonnil hh))

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
