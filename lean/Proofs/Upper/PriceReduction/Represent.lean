import Statements.PriceReduction
import Proofs.Upper.FrozenPrices.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L B D E M R p : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z q : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O}

theorem Layout.fixed.diff (hz : G.fixed s U z) (hq : G.fixed s U q) :
    G.fixed s U (z-q) := by
  intro i hi t ht he
  simp only [Pi.sub_apply,hz i hi t ht he,hq i hi t ht he]

variable [Fintype I] [Fintype O]

theorem Runs.refine (hx : Runs X G s U A b) (hv : ∀ t ∈ s.times, ∀ a, (F t a).Valid (A.next S).space)
    (hs : ∀ t ∈ s.times, ∀ a, (F t a).smaller ((X t).frame a)) : Reduced X G s U A S b F :=
  ⟨⟨⟨hx.regular,hx.live,(fun i hi t ht he => by
    obtain ⟨ho,hm,hj⟩ := hx.joins i hi t ht he
    exact ⟨ho,hm,hj⟩),hx.left,hx.right⟩,hx.good,hx.width,
    fun t ht => (hx.valid t ht).refine (hv t ht) (hs t ht)⟩,hs⟩

theorem Runs.diff (hx : Runs X G s U A b) (he : G.fixed s U (fun t => (X t).price))
    (hq : G.fixed s U q) (hf : Refinement X s F q B θ) :
    Admissible (X.refine F) G s U ((fun t => (X t).price)-q) := by
  refine ⟨he.diff hq,?_⟩
  intro t ht a j
  have hp := ((hx.valid t ht).prices a).smaller ((hx.valid t ht).spaces a) (hf.smaller t ht a)
  change evaluate (applyInt ((X t).copy a) ((F t a).gen j)) ((X t).price-q t) = 0
  rw [evaluate_sub,← hp j,hf.agree t ht a j,sub_self]

variable [Fintype K]

theorem Frozen.represent (hz : Frozen X G s U V A b δ z) (hq : G.fixed s U q)
    (hf : Refinement (X.move z) s F q B θ) :
    ∃ w, Admissible (X.refine F) G s U w ∧
      ∀ t ∈ s.times, ∀ i, |(X t).price i - w t i| ≤ θ + δ := by
  refine ⟨_,hz.runs.diff hz.fixed hq hf,?_⟩
  intro t ht i
  change |(X t).price i - ((X t).price i + z t i - q t i)| ≤ _
  rw [show (X t).price i - ((X t).price i + z t i - q t i) = q t i - z t i by ring]
  exact (abs_sub ..).trans (add_le_add (hf.bound t ht i) (hz.small t ht i))

end VASS.Ordinary.Travel.Pricing
