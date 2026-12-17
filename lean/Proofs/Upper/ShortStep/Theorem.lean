import Proofs.Upper.ShortStep.Bounds

/-! Complete the step from prices at k tested sites to shortening at
k+1. The common bound is chosen before either finite index type or
the type of the additional labels is introduced. -/

namespace VASS.Ordinary.Travel.Pricing

open Bounds Tiles Function Shorten

namespace CI

variable {d k i j c l L C a b x y q : ℕ} {f : ℕ → ℕ}

theorem short_step : ShortStep := by
  obtain ⟨a,ha,hr,hz,hb⟩ := short_constants
  refine ⟨a,?_⟩
  intro d k q hd f hf hp x hx l L hl hL
  let B := f^[elementary a q] x
  refine ⟨B,B,le_rfl,le_rfl,?_⟩
  intro I K U _ _ hi hk D A W V hg hu hv hh hn
  have hr' : Fintype.card (K × Fin d) + Fintype.card I ≤ elementary a q := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact (Nat.add_le_add (Nat.mul_le_mul (hk.trans hl) hd) (hi.trans hl)).trans (hr _)
  have he : L+1 ≤ f x := by
    have := (elementary_ge a x).trans (hf.step x)
    omega
  obtain ⟨C,hc,ht⟩ := hp (f x) (hf.next hx) _ 0 _ hr' (Nat.zero_le _) he
  have h := short_cover ha hz hb hf hd hx hr' hL hc
  exact band_loop k C (L+1) B D A W V (Nat.succ_pos _) ht h
    (fun a => more_edge (hg a)) (fun _ _ he => (hu _ _ he).trans (Nat.le_succ _))
    hv hh hn

end CI

theorem uniform_plans : UniformPlans := price_recursion CI.price_step CI.short_step

theorem high_prices : HighPrices := high_from_plans uniform_plans

end VASS.Ordinary.Travel.Pricing
