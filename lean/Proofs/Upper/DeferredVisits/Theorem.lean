import Proofs.Upper.QuietPayment.Range
import Proofs.Upper.PaidAlphabet.Induction

/-! One outer height choice for the whole word, with quiet
intervals left to the interpretation of the answers. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy

namespace Alphabet

variable {d L a b c k n K N M h i j p q z l t B e D r : ℕ} {G : List (Arc d)}
    {A : Chunk d} {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ}
    {C : Visit d L} {cs ds us vs : List (Visit d L)} {Ω Ω' : Finset (Letter d L)}
    {I : Entrances G A L} {V : SelectionRule G A T}
    {Q : Stock d → List (Visit d L) → Prop} {m : List (Stock d)}

theorem deferred_visits : DeferredVisits := by
  obtain ⟨c,hc⟩ := quiet_ranges
  refine ⟨c,?_⟩
  intro d L G A T V I n K μ R p q test hR hk hK hpay a b x cs hv hn hx hp
  let D := ratio c d L n K
  obtain ⟨hD,rule⟩ := hc G A T n K hk hK
  have he : ClassQuery V I (Quiet T n K D) n μ R p q 0 := by
    intro a b x cs hv hn hx hp hquiet i j z hi hj hw
    rw [Nat.zero_add] at hw
    exact ⟨i,j,⟨le_rfl,le_rfl,hw⟩,(hpay a b x cs hv hn hx hp hquiet).map
      (V.relax (test.increasing (hR hi)) (hR hj))⟩
  have h := query_letters test hR he rule hD hK hk Finset.univ a b x cs hv hn hx hp
    (fun _ _ => Finset.mem_univ _)
  rwa [Finset.card_univ] at h

end Alphabet
end VASS.Ordinary.Raw.Terminal.Outer
