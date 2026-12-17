import Proofs.Upper.OrthantReturns.Words
import Proofs.Upper.OrthantReturns.Cost
import Proofs.Upper.Conic.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Ledger Linear.Selection

namespace Retain

variable {d n P a b c K L E B : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T R J : Finset (Fin d)} {i : Fin d} {x y z w v : Stock d}
    {p q r t u s m : List (Stock d)} {I : Letter d P} {Ω : Finset (Letter d P)}
    {C D : Visit d P} {cs ds us vs es : List (Visit d P)} {α β : ℝ}
variable {γ : Row d} {N U : Type} [Fintype N] [Fintype U] {f : N → Stock d}
    {s : N → ℝ} {w₀ : N → List (Arc d)}

theorem orthant_returns : OrthantReturns := by
  intro d G T a γ z hγ h
  obtain ⟨n,hn,f,s,hf,hs,he⟩ := few_terms _ _ (orthant_offer hγ h)
  choose w hw ew using (fun i => (hf i).1)
  have hz : ∀ i, SameSigns z (f i) := fun i => (hf i).2
  refine ⟨n,by simpa [Stock,Module.finrank_pi] using hn,w,s,?_⟩
  simp only [ew]
  exact ⟨hs,hw,hz,he,(SameSigns.refl z).variation_eq hz he,
    fun I => (SameSigns.refl z).spent_eq hz he I⟩

end Retain
end VASS.Ordinary.Raw.Terminal
