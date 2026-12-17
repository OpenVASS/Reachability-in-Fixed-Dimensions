import Statements.GuardedVisits
import Proofs.Upper.DeferredVisits.Theorem

/-! Retention and supply preserve both the labels and the precise
cut ranges of the modified prefix. Consequently all transfers
in the alphabet induction use only permitted movements. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L a b k p q : ℕ} {G : List (Arc d)} {A : Chunk d}
    {T : Finset (Fin d)} {x : Stock d} {μ R : ℕ → ℕ} {cs : List (Visit d L)}
    {V : SelectionRule G A T}

theorem Query.of_accepts (go : V.Accepts cs → Query V x a b cs μ R p q k) :
    Query V x a b cs μ R p q k := by
  by_cases hc : V.Accepts cs
  · exact go hc
  intro i j z _ _ hw
  exact ⟨i,j,⟨le_rfl,le_rfl,(Nat.add_le_add_left
    (Scan.width_mono d (Nat.le_add_left ..)) _).trans hw⟩,
    SelectionRule.under_iff.mpr fun h => (hc h).elim⟩

theorem guarded_visits : GuardedVisits := by
  obtain ⟨c,hc⟩ := quiet_ranges
  refine ⟨c,?_⟩
  intro d L G A T V I n K e μ R p q test hR hk hK hpay a b x cs hv hn hx hp hacc
  let D := ratio c d L n K
  obtain ⟨hD,rule⟩ := hc G A T n K hk hK
  have he : ClassQuery V I (Quiet T n K D) n μ R p q e :=
    fun a b x cs hv hn hx hp hq => Query.of_accepts (hpay a b x cs hv hn hx hp hq)
  have h := query_letters test hR he rule hD hK hk Finset.univ a b x cs hv hn hx hp
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h
  intro i j z hi hj hw
  obtain ⟨u,v,h₁,h₂⟩ := h i j z hi hj hw
  exact ⟨u,v,h₁,SelectionRule.under_iff.mp h₂ hacc⟩

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
