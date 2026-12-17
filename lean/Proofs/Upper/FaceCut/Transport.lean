import Proofs.Upper.FaceCut.Theorem
import Proofs.Upper.PaidVisits.Ask

/-! A doubled site budget on the original word absorbs a split of
each old visit. The scale interval and test count are unchanged. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem Ask.recover (h : Ask G C T x a b ds μ τ l j k) (hc : Coarsens (moves cs) (moves ds))
    (hn : ds.length ≤ 2*cs.length) (hm : ∀ v, 2*μ v ≤ ν v) :
    Ask G C T x a b cs ν τ l j k := by
  intro i j z hi hj hw
  obtain ⟨u,v,hwin,hcover⟩ := h i j z hi hj hw
  refine ⟨u,v,hwin,?_⟩
  intro h₁ h₂ h₃ h₄ h₅
  obtain ⟨t,ht,hl,he,hp⟩ := hcover h₁ h₂ h₃ h₄ h₅
  have hmn : μ (τ u) ≤ ν (τ u) := by have := hm (τ u); omega
  refine ⟨t,ht.relax hmn le_rfl,?_,hc.preserves.trans he,hp⟩
  apply hl.trans
  apply (Nat.mul_le_mul_right _ hn).trans
  rw [Nat.mul_comm 2 cs.length,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (hm _)

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
