import Proofs.Upper.CreditRates.Fraction

/-! Use β = δ⁵ r / U. Two divisions of an incoming
parameter cost at most δ². One extra δ covers the price
of TM, one covers the height ratio and one is the share. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Greedy.Marks

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R D S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {B : Thresholds} {C W : ℕ} {U₀ H₀ : ℝ} {i₀ : Fin d}
    {Ω : Finset (Letter d P)} {τ : Kind d P} {Λ : Finset (GapLabel d P)}
    {u v w t : List (View d P)} {Y Y' : View d P}
    {gs hs : List (List (View d P))} {tag : View d P → Finset (Kind d P)}
variable {kinds : Finset (Kind d P)} {funds : List (Sponsor d P)} {debt : Sponsor d P}
variable {k' n' h' M' c' o J : ℕ} {μ ν R₀ : ℕ → ℕ}
open Reservation (units units_le units_nonneg units_add units_bound scene_mono)

theorem credit_rates : CreditRates := by
  intro d C K J N ℓ B Z r U H δ F hb hz hc hc' hk hn hℓ hr hr'
  have hδ : 0 < δ := fraction.pos _
  have hu := hb.pos
  let β := δ^5*r/U
  have hβ : 0 ≤ β := by unfold β; positivity
  have he : β*U = δ^5*r := div_mul_cancel₀ _ hu.ne'
  have h₁ := fraction.of_unit hn
  have h₂ : δ^2 ≤ F.share := by
    rw [sq]
    exact mul_le_mul h₁ (fraction.of_reciprocal hz.2.1) hδ.le (by positivity)
  have h₃ : δ^2 ≤ F.limit := by
    rw [sq]
    exact mul_le_mul h₁ (fraction.of_reciprocal hz.2.2) hδ.le (by positivity)
  have h₄ : δ^4 ≤ F.share*F.limit := by
    rw [show δ^4 = δ^2 * δ^2 by ring]
    exact mul_le_mul h₂ h₃ (by positivity) ((by positivity : 0 ≤ δ^2).trans h₂)
  have hrh : r ≤ B.high ℓ := by
    refine (le_mul_of_one_le_left hr.le (by exact_mod_cast hc : (1:ℝ) ≤ C)).trans ?_
    exact (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg C)).trans
      (hb.affordable ℓ 0 (Nat.zero_le _))
  have hlow : δ*U ≤ B.high ℓ := by
    calc
      δ*U ≤ δ*(K*B.high (d+1)) := mul_le_mul_of_nonneg_left hb.cost hδ.le
      _ = (K*δ)*B.high (d+1) := by ring
      _ ≤ B.high (d+1) := mul_le_of_le_one_left (hb.positive _).le
        ((fraction.half (hk.trans (Nat.le_succ _))).trans (by norm_num))
      _ ≤ _ := hb.decreasing (by omega)
  refine ⟨β,hβ,?_,?_,?_⟩
  · exact (div_le_iff₀ hu).mpr
      (mul_le_mul (pow_le_of_le_one hδ.le (fraction.unit J) (by decide : 5 ≠ 0))
        (hrh.trans (hb.unit _)) hr.le hδ.le)
  · calc
      (C:ℝ)*(β*U) = (C*δ)*(δ^4*r) := by rw [he];ring
      _ ≤ δ^4*r := mul_le_of_le_one_left (by positivity)
        ((fraction.half (hc'.trans (Nat.le_succ _))).trans (by norm_num))
      _ ≤ _ := mul_le_mul_of_nonneg_right h₄ hr.le
  calc
    δ^7*r = δ*(δ*(β*U)) := by rw [he]; ring
    _ = δ*(β*(δ*U)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow hβ) hδ.le

theorem new_sponsor : NewSponsor := by
  classical
  intro d P L J G A V T x B D funds τ Y β w δ M hl hβ hm hv ha hc hw
  let f : Stock d := fun i => if i ∈ τ.1 then 0 else β*M
  have hf : 0 ≤ f := by
    intro i
    change 0 ≤ if i ∈ τ.1 then 0 else β*M
    split
    · exact le_rfl
    exact mul_nonneg hβ hm
  let E : Sponsor d P := ⟨Y.item,f,hv.admits,hf⟩
  have he (i) (hi : i ∈ T \ τ.1) : E.cap i = β*M :=
    if_neg (Finset.mem_sdiff.mp hi).2
  refine ⟨E,rfl,fun i hi => if_pos hi,fun i hi => (he i hi).le,?_⟩
  exact assign_request V T x B D funds τ Y E δ (δ^7) w ha rfl
    (pow_pos (fraction.pos _) _) (pow_le_one₀ (fraction.pos _).le (fraction.unit _))
    (fraction.seventh hl) (fun i hi => by rw [he i hi];exact hc) hw

end VASS.Ordinary.Raw.Terminal.Redemption.Plain
