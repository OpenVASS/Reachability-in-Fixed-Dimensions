import Proofs.Upper.PriceStep.Sequence

namespace VASS.Ordinary.Travel.Pricing

open Linear Shorten Bounds Function

variable {d k i j n o p L B C D E M H R q r l c N m a b t u w x y z : ℕ}
    {S : Shorten.Setup} {A : Data}
    {f g : ℕ → ℕ}

namespace CI

variable {G T V : ℕ → ℕ}
    {U : ℕ}

theorem Builds.plans (h : Builds a) (he : Sufficient b)
    (hf : Enough (a+b+1) f) (hs : ShortAt d k (elementary (a+b+1) q) f)
    (hd : d ≤ q) (hi : i ≤ q) (hj : j ≤ q) (hx : q ≤ x) (hl : L ≤ x) :
    ∃ C, C ≤ f^[elementary (a+b+1) q] x ∧ PricePlan d k i j L C := by
  let g := f^[2]
  have hg : Enough a g := (hf.smaller (by omega : a ≤ a+b+1)).iterated (by decide)
  have hs' := hs.double hf (by omega : a ≤ a+b+1)
  let r := Common.rounds (i+1)
  let m := g^[calls i*r] (g x)
  have hu : g x ≤ m := iterate_nat_le hg.ge (Nat.zero_le _) _
  have hm := (hg.ge x).trans hu
  have h₀ : 1 ≤ g x := by
    have h₀ := (elementary_ge (a+b+1) x).trans (hf.step x)
    exact (by omega : 1 ≤ f x).trans (hf.ge _)
  have hz := hf.ge m
  have hc := (hf.smaller (by omega : b ≤ a+b+1)).step m
  have ht := he i m ((hi.trans hx).trans hm)
  have hn := (he i q hi).1.trans (Budget.elementary_index (by omega : b ≤ a+b+1) q)
  refine ⟨f m,?_,(h₀.trans hu).trans hz,m,hl.trans hm,hz,
    ht.2.1.trans (Nat.cast_le.mpr hc),ht.2.2.trans (Nat.cast_le.mpr hc),?_⟩
  · refine le_trans (le_of_eq ?_) (iterate_nat_le hf.ge hn x)
    rw [totalCalls,iterate_succ_apply',iterate_mul,iterate_succ_apply]
  intro E hE M
  exact h.rounds hg hs' hd hi hj (hx.trans (hg.ge _)) (hl.trans (hg.ge _)) h₀ r hz hE M

theorem price_step : PriceStep := by
  obtain ⟨a,h⟩ : ∃ a, Builds a := prepared_stage
  obtain ⟨b,he⟩ := sufficient
  refine ⟨a+b+1,?_⟩
  intro d k q hd f hf hs x hx i j L hi hj hl
  exact h.plans he hf hs hd hi hj hx hl

end CI

end VASS.Ordinary.Travel.Pricing
