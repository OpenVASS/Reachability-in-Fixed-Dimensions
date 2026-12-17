import Proofs.Upper.PricePlan.Terms

namespace VASS.Ordinary.Travel.Pricing

open Linear Linear.Timeline Finset Matrix Span Shorten
open scoped Classical

variable {d h t a n E M L p k j R : ℕ} {I J K : Type} {A : Data} {b : ℝ} {m B C D H l c : ℕ}
    {T : K → Term d I J} {F W : Account I} {date : K → ℕ} {x : K → ℝ}
    {y : I → ℝ} {U V P : Finset I} {i : I} {u : K}
    {Q : K → Query d J} {Z : K → I → Arc d → ℤ}

variable [Fintype I] [Fintype J] [Fintype K]

theorem PricePlan.account (hp : PricePlan d d (Fintype.card I) (Fintype.card J) L C)
    (hc : C ≤ B) (he : 1 ≤ E) (hq : ∀ a, (Q a).Ready L)
    (hs : ∀ a, (Q a).Small M) (hl : ∀ a, Limited (Q a).graph (Z a) L)
    (hh : 0 < h) (hf : F.Pays h date (fun a => readings (Z a) (Q a).word) x)
    (ht : ∀ a, x a ≠ 0 → ∀ r, 1 ≤ r → r ≤ pricePower C E M → ∀ y, (Q a).substitute r y →
      -((L:ℝ) * y.length) ≤ F.rate (date a) ⬝ᵥ readings (Z a) y)
    (hpos : ∀ i, 1 ≤ F.rate 0 i) :
    -F.value date (fun a => readings (Z a) (Q a).word) x ≤
      B * (size (F.input 0) + F.charge h + (∑ a, x a * (Q a).word.length) / (E:ℝ)) := by
  obtain ⟨_,m,hm,_,hj,_,hr⟩ := hp
  have hd := Query.dated hq hs hl hh hf ht
  have hb : Balanced F h date (Query.priced Q Z F date) x univ :=
    fun t ht i _ => hf.balance t ht i
  have hh' := hd.high (hr E he M) (Nat.cast_le.mpr hm) hb hpos
  rw [Query.priced_cost] at hh'
  refine hh'.trans (mul_le_mul_of_nonneg_right (hj.trans (Nat.cast_le.mpr hc)) ?_)
  change 0 ≤ (∑ i, F.input 0 i) + F.charge h + (∑ a, x a * (Q a).word.length) / (E:ℝ)
  exact add_nonneg (add_nonneg (sum_nonneg (fun i _ => hf.left 0 hh i)) hf.charge_nonneg)
    (div_nonneg (sum_nonneg (fun a _ => mul_nonneg (hf.nonneg a) (Nat.cast_nonneg _)))
      (Nat.cast_nonneg _))

theorem high_from_plans : PlanPrices := by
  rintro ⟨c,hc,hp⟩
  refine ⟨c,hc,?_⟩
  intro L hL d I J K _ _ _ hd hi hj Q E hq he
  obtain ⟨C,hb,h⟩ := hp L hL d _ _ hd hi hj
  obtain ⟨M,hs⟩ := Query.common_size Q
  refine ⟨pricePower C E M,pricePower_pos ..,?_⟩
  intro Z h' F date x v hl hh hf hpos ht
  exact h.account hb he hq hs hl hh hf ht (hpos 0)

end VASS.Ordinary.Travel.Pricing
