import Statements.SamplePlan
import Proofs.Upper.SampledTravel.Theorem
import Proofs.Upper.RenewalPrice.Cost

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices

open Travel Linear Linear.Ordered Linear.Ledger Retain Matrix
open Linear.Grouping Travel.Pricing Outer.RankSelection Bounds

variable {d n P D L H C E c e b j : ℕ} {S : Positions d n P} {T R O U : Finset (Fin d)}
    {V : Space d} {G : List (Arc d)} {A : Chunk d} {I : Letter d P}
    {x y z : Stock d} {p q : List (Stock d)} {α β δ ε s M F : ℝ} {i : Fin d}
    {K : Type} [Fintype K] {f : Fin n → Stock d} {ρ : ℕ → Stock d}
    {a : ℕ → ℝ} {power : ℕ → ℕ} {W : Schedule S D L O T x s power K}


theorem variation_price (c e : ℕ) :
    ∃ v, ∀ d D L C, d ≤ D → L ≤ elementary c (D+1) → C ≤ price e L →
      variationFactor d D C ≤ price v D := by
  let X := {p : ℕ × ℕ × ℕ × ℕ // p.1 ≤ p.2.1 ∧ p.2.2.1 ≤ elementary c (p.2.1+1) ∧
    p.2.2.2 ≤ price e p.2.2.1}
  let B (p : X) := p.val.2.1
  have ht := RR.start B
  have hd : Within (RR.family B) (fun p => p.val.1) := ht.lower fun p => p.property.1
  have hl : Within (RR.family B) (fun p => p.val.2.2.1) :=
    ((ht.add (.const 1)).elementary c).lower fun p => p.property.2.1
  have hc : Within (RR.family B) (fun p => p.val.2.2.2) :=
    (RR.nested hl e).lower fun p => p.property.2.2
  have h := (Within.const 4).mul ((hc.mul (((Within.const 2).mul hd).add (.const 1))).add (.const 1))
  obtain ⟨v,hv⟩ := (hd.mul ht).mul h
  exact ⟨v,fun d D L C hd hl hc => hv ⟨(d,D,L,C),hd,hl,hc⟩⟩

theorem Schedule.uniform (W : Schedule S D L O T x s (pricePower C (denominator L C)) K)
    (hg : BoundUpdates S.graph D) (ho : T ⊆ O)
    (hp : PricePlan (d+1) (d+1) d (Fintype.card (Tests d P)) L C)
    (hV : ∀ t z, S.offers t z → z ∈ V) (h : variationFactor d D C ≤ H) :
    Weighed V O T x W.moves W.rate s H := by
  have hs := (sq_nonneg _).trans W.error
  have ht : W.tol ≤ s := (le_mul_of_one_le_left W.positive.le
    (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans W.jumps
  refine ⟨fun t => hV t _ (W.actual.offers t),W.actual.paid,
    ⟨W.priced.1,W.priced.2.1,fun t h i hi hj => (W.priced.2.2 t h i hi hj).trans ht⟩,?_⟩
  intro U a z M F hu ha hz q
  exact (sampled_travel W U a z M F hu ho hp hg ha hz).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h)
      (add_nonneg (add_nonneg (add_nonneg ha.cap ha.fee) hs) (travel_nonneg _ _)))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR.Prices
